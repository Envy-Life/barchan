//! The address of every contract that a transaction tried to create, whether or not the creation lasted.
//!
//! Anvil's call trace gives no address for a creation that failed, so each one is worked out here from what its
//! creator handed to the EVM. A case that says that a contract has no code thus shows that something tried to put it there.

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::address::Address;
use crate::compat::encode;
use crate::compat::exec::{create_address, create2_address, word};
use crate::compat::rpc;
use crate::tools::anvil::Node;

/// Lists the frames of the creations inside a transaction. `step` runs before each instruction, so it reads the nonce
/// before the creation raises it. An instruction that cannot pay for itself starts no frame and is no attempt.
const TRACER: &str = "{
    last: null, attempts: [],
    step: function (log, db) {
        var op = log.op.toString();
        if (op == 'CREATE') this.last = { nonce: db.getNonce(log.contract.getAddress()) };
        if (op == 'CREATE2') this.last = { salt: '0x' + log.stack.peek(3).toString(16) };
    },
    fault: function () {},
    enter: function (frame) {
        if (frame.getType().indexOf('CREATE') != 0) return;
        this.last.creator = toHex(frame.getFrom());
        this.last.init = toHex(frame.getInput());
        this.attempts.push(this.last);
    },
    exit: function () {},
    result: function () { return this.attempts; }
}";

/// What a frame's creator chose: a nonce for a `CREATE`, or a salt for a `CREATE2`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Attempt {
    creator: String,
    init: String,
    nonce: Option<u64>,
    salt: Option<String>,
}

impl Attempt {
    fn address(&self) -> Result<Address> {
        let creator = Address::parse(&self.creator)?;
        match (self.nonce, &self.salt) {
            (Some(nonce), None) => Ok(create_address(&creator, nonce)),
            (None, Some(salt)) => Ok(create2_address(&creator, &word(&even(salt))?, &encode::hex_bytes(&self.init)?)),
            _ => bail!("a creation needs exactly one of a nonce and a salt"),
        }
    }
}

/// `hex` with a leading zero if it has an odd number of digits: a number has no fixed width in JavaScript.
fn even(hex: &str) -> String {
    let digits = hex.trim_start_matches("0x");
    format!("0x{}{digits}", if digits.len() % 2 == 1 { "0" } else { "" })
}

/// The address of each creation inside the mined transaction `hash`, in the order in which they started.
pub fn attempted(node: &Node, hash: &str) -> Result<Vec<Address>> {
    let found = rpc::request(node, "debug_traceTransaction", json!([hash, { "tracer": TRACER }]))?;
    addresses(found).with_context(|| format!("the creations inside {hash}"))
}

fn addresses(found: Value) -> Result<Vec<Address>> {
    let attempts: Vec<Attempt> = serde_json::from_value(found)?;
    attempts.iter().map(Attempt::address).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_attempt_has_the_address_that_its_creator_chose() {
        // The nonce from the Ethereum wiki's example, and example 4 of EIP-1014, whose salt starts with zeros.
        let by_nonce = json!({ "creator": "0x6ac7ea33f8831ea9dcc53393aaa88b25a785dbf0", "init": "0x", "nonce": 1 });
        let by_salt = json!({
            "creator": "0x00000000000000000000000000000000deadbeef", "init": "0xdeadbeef", "salt": "0xcafebabe",
        });
        let found = addresses(json!([by_nonce, by_salt])).unwrap();
        let found: Vec<String> = found.iter().map(Address::to_string).collect();
        assert_eq!(found, ["0x343c43a37d37dff08ae8c4a11544c718abb4fcf8", "0x60f3f640a8508fc6a86d45df051962668e1e8ac7"]);
        assert_eq!((even("0x7"), even("0x0"), even("0x17")), ("0x07".into(), "0x00".into(), "0x17".into()));
    }

    #[test]
    fn an_attempt_without_its_choice_is_an_error() {
        let creator = "0x00000000000000000000000000000000deadbeef";
        let neither = json!([{ "creator": creator, "init": "0x" }]);
        let both = json!([{ "creator": creator, "init": "0x", "nonce": 1, "salt": "0x1" }]);
        for found in [Value::Null, neither, both] {
            assert!(addresses(found.clone()).is_err(), "{found}");
        }
    }
}
