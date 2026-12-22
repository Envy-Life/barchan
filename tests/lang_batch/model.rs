//! The independent model of `batch` and `batch_alt`: what each call must return, log and store, from the contracts'
//! documentation. It shares no code with the compiler's stages.

use std::collections::BTreeMap;
use std::fmt;

use num_bigint::BigUint;

use barchan::address::Address;
use barchan::codegen::abi::keccak256;
use barchan::word::to_word;

use crate::lang_support::Expect;

/// Which project a deployment comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `batch`: the owner holds the supply and alone may pay.
    Payroll,
    /// `batch_alt`: the operator holds the supply and may pay too, up to the cap.
    Treasury,
}

/// Constructor arguments. A payroll has only `first` and `amount`.
#[derive(Debug, Clone)]
pub struct Setup {
    pub kind: Kind,
    pub first: Address,
    pub agent: Address,
    /// The payroll's supply, or the treasury's supply in units of 100.
    pub amount: BigUint,
    pub cap: BigUint,
}

impl Setup {
    /// The ABI encoding of the constructor's arguments.
    pub fn args(&self) -> Vec<u8> {
        match self.kind {
            Kind::Payroll => [self.first.word(), to_word(&self.amount)].concat(),
            Kind::Treasury => {
                [self.first.word(), self.agent.word(), to_word(&self.amount), to_word(&self.cap)].concat()
            }
        }
    }
}

#[derive(Clone)]
pub enum Call {
    Pay {
        mode: u8,
        count: BigUint,
        payments: [(Address, BigUint); 4],
    },
    SetOwner(Address),
    /// Only a treasury has this entry point.
    SetOperator(Address),
}

impl Call {
    pub fn data(&self) -> Vec<u8> {
        let (signature, words) = match self {
            Call::Pay { mode, count, payments } => {
                let mut words = vec![to_word(&(*mode).into()), to_word(count)];
                for (to, amount) in payments {
                    words.extend([to.word(), to_word(amount)]);
                }
                ("pay(uint8,uint256,address,uint256,address,uint256,address,uint256,address,uint256)", words)
            }
            Call::SetOwner(next) => ("setOwner(address)", vec![next.word()]),
            Call::SetOperator(next) => ("setOperator(address)", vec![next.word()]),
        };
        calldata(signature, &words)
    }
}

impl fmt::Display for Call {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Call::Pay { mode, count, payments } => {
                write!(f, "pay(mode {mode}, count {count}")?;
                payments.iter().try_for_each(|(to, amount)| write!(f, ", {amount} to {to}"))?;
                f.write_str(")")
            }
            Call::SetOwner(next) => write!(f, "setOwner({next})"),
            Call::SetOperator(next) => write!(f, "setOperator({next})"),
        }
    }
}

pub fn calldata(signature: &str, words: &[[u8; 32]]) -> Vec<u8> {
    let mut data = keccak256(signature.as_bytes())[..4].to_vec();
    data.extend(words.iter().flatten());
    data
}

/// One expected log: its topics and data.
pub type Log = (Vec<[u8; 32]>, Vec<u8>);

/// The logs in hex, in order, for messages.
pub fn show_logs(logs: &[Log]) -> String {
    let show = |(topics, data): &Log| {
        let topics: Vec<String> = topics.iter().map(hex::encode).collect();
        format!("({} | {})", topics.join(" "), hex::encode(data))
    };
    format!("[{}]", logs.iter().map(show).collect::<Vec<_>>().join(", "))
}

/// A view call: its signature, arguments and result.
pub type View = (&'static str, Vec<[u8; 32]>, [u8; 32]);

/// How a call or creation ends, and the logs it leaves.
#[derive(Debug)]
pub struct Step {
    pub end: Expect,
    pub logs: Vec<Log>,
}

/// A deployed contract's state.
#[derive(Debug, Clone)]
pub struct Model {
    pub kind: Kind,
    pub owner: Address,
    pub operator: Address,
    pub supply: BigUint,
    pub balances: BTreeMap<Address, BigUint>,
    pub cap: BigUint,
    /// One more caller whom the policy admits, for the test that changes the shared policy.
    pub admitted: Option<Address>,
}

fn event(signature: &str, indexed: &[Address], data: &[[u8; 32]]) -> Log {
    let mut topics = vec![keccak256(signature.as_bytes())];
    topics.extend(indexed.iter().map(Address::word));
    (topics, data.concat())
}

fn owner_changed(from: Address, to: Address) -> Log {
    event("OwnerChanged(address,address)", &[from, to], &[])
}

fn operator_changed(from: Address, to: Address) -> Log {
    event("OperatorChanged(address,address)", &[from, to], &[])
}

fn transfer(from: Address, to: Address, value: &BigUint) -> Log {
    event("Transfer(address,address,uint256)", &[from, to], &[to_word(value)])
}

fn too_big(n: &BigUint) -> bool {
    n.bits() > 256
}

const OVERFLOW: u8 = 0x11;

impl Model {
    /// The state and logs after construction, or how it fails.
    pub fn create(setup: &Setup) -> (Option<Model>, Step) {
        let fail = |end| (None, Step { end, logs: vec![] });
        let treasury = setup.kind == Kind::Treasury;
        let (holder, supply) =
            if treasury { (setup.agent, &setup.amount * 100u32) } else { (setup.first, setup.amount.clone()) };
        // The base arguments are evaluated before any constructor body runs.
        if too_big(&supply) {
            return fail(Expect::Panics(OVERFLOW));
        }
        if setup.first == Address::ZERO || holder == Address::ZERO {
            return fail(Expect::Rejects);
        }
        let mut logs = vec![owner_changed(Address::ZERO, setup.first)];
        if treasury {
            logs.push(operator_changed(Address::ZERO, setup.agent));
        }
        logs.push(transfer(Address::ZERO, holder, &supply));
        let model = Model {
            kind: setup.kind,
            owner: setup.first,
            operator: if treasury { setup.agent } else { Address::ZERO },
            balances: BTreeMap::from([(holder, supply.clone())]),
            supply,
            cap: setup.cap.clone(),
            admitted: None,
        };
        (Some(model), Step { end: Expect::Returns(vec![]), logs })
    }

    pub fn balance(&self, who: Address) -> BigUint {
        self.balances.get(&who).cloned().unwrap_or_default()
    }

    /// Applies `call` from `caller`. A failure changes nothing and leaves no logs.
    pub fn apply(&mut self, caller: Address, call: &Call) -> Step {
        let mut next = self.clone();
        match next.run(caller, call) {
            Ok((data, logs)) => {
                *self = next;
                Step { end: Expect::Returns(data), logs }
            }
            Err(end) => Step { end, logs: vec![] },
        }
    }

    fn authorized(&self, who: Address) -> bool {
        let operator = self.kind == Kind::Treasury && who == self.operator && who != Address::ZERO;
        who == self.owner || operator || self.admitted == Some(who)
    }

    fn run(&mut self, caller: Address, call: &Call) -> Result<(Vec<u8>, Vec<Log>), Expect> {
        let require = |ok: bool| if ok { Ok(()) } else { Err(Expect::Rejects) };
        let mut logs = vec![];
        match call {
            Call::SetOwner(next) => {
                require(caller == self.owner && *next != Address::ZERO)?;
                logs.push(owner_changed(self.owner, *next));
                self.owner = *next;
                if self.kind == Kind::Treasury {
                    logs.push(operator_changed(self.operator, Address::ZERO));
                    self.operator = Address::ZERO;
                }
                Ok((vec![], logs))
            }
            Call::SetOperator(next) => {
                require(self.kind == Kind::Treasury && caller == self.owner)?;
                logs.push(operator_changed(self.operator, *next));
                self.operator = *next;
                Ok((vec![], logs))
            }
            Call::Pay { mode, count, payments } => {
                require(*mode <= 1 && self.authorized(caller) && *count <= 4u32.into())?;
                let count = usize::try_from(count.iter_u32_digits().next().unwrap_or(0)).unwrap();
                let (mut paid, mut total) = (0u32, BigUint::ZERO);
                for (to, amount) in &payments[..count] {
                    if *amount == BigUint::ZERO {
                        require(*mode == 1)?;
                        break;
                    }
                    let held = self.balance(caller);
                    require(caller != Address::ZERO && *to != Address::ZERO && *amount <= held)?;
                    require(self.kind == Kind::Payroll || *amount <= self.cap)?;
                    // Debit, then credit what the recipient holds after the debit: right for a self-payment too.
                    self.balances.insert(caller, held - amount);
                    let credited = self.balance(*to) + amount;
                    self.balances.insert(*to, credited);
                    logs.push(transfer(caller, *to, amount));
                    paid += 1;
                    total += amount;
                    if too_big(&total) {
                        return Err(Expect::Panics(OVERFLOW));
                    }
                }
                let sums = [to_word(&paid.into()), to_word(&total)];
                logs.push(event(
                    "BatchPaid(address,uint8,uint256,uint256)",
                    &[caller],
                    &[to_word(&(*mode).into()), sums[0], sums[1]],
                ));
                Ok((sums.concat(), logs))
            }
        }
    }

    /// Every storage word the contract may hold for `accounts`: `(what, slot, word)`. The slots are the ones that
    /// `solc --storage-layout` reports for the Solidity peers.
    pub fn storage(&self, accounts: &[Address]) -> Vec<(String, [u8; 32], [u8; 32])> {
        let slot = |n: u32| to_word(&n.into());
        let mut words = vec![("owner".to_owned(), slot(0), self.owner.word())];
        let balances = match self.kind {
            Kind::Payroll => {
                words.push(("supply".to_owned(), slot(1), to_word(&self.supply)));
                2
            }
            Kind::Treasury => {
                words.push(("operator".to_owned(), slot(1), self.operator.word()));
                words.push(("supply".to_owned(), slot(2), to_word(&self.supply)));
                words.push(("cap".to_owned(), slot(4), to_word(&self.cap)));
                3
            }
        };
        // The mapping's own slot stays empty.
        words.push(("balances' root".to_owned(), slot(balances), [0; 32]));
        for who in accounts {
            let entry = keccak256(&[who.word(), slot(balances)].concat());
            words.push((format!("balance of {who}"), entry, to_word(&self.balance(*who))));
        }
        words
    }

    /// Every view call, with one balance for each of `accounts`.
    pub fn views(&self, accounts: &[Address]) -> Vec<View> {
        let mut views = vec![("owner()", vec![], self.owner.word()), ("totalSupply()", vec![], to_word(&self.supply))];
        if self.kind == Kind::Treasury {
            views.push(("operator()", vec![], self.operator.word()));
            views.push(("cap()", vec![], to_word(&self.cap)));
        }
        views.extend(accounts.iter().map(|a| ("balanceOf(address)", vec![a.word()], to_word(&self.balance(*a)))));
        views
    }
}
