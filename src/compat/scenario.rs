//! Lowers a scenario case to messages, with every expectation from the independent world model.
//!
//! The scenario names each component as a contract of the same name (`contract P P`). `pins` add values derived
//! by hand. A pin that contradicts the model is a broken expectation, whatever either side does.

use std::collections::BTreeMap;
use std::fmt;

use anyhow::{Context, Result, bail, ensure};

use crate::address::Address;
use crate::compat::case::{CREATED_CODE, Case, Expect, Kind};
use crate::compat::exec::{Env, Expected, Message, encoded, hex_of};
use crate::oracle::Oracle;
use crate::oracle::world::{self, World};
use crate::scenarios::{Deployments, Line, LineKind};
use crate::tools::anvil::Log;
use crate::word::to_word;

/// Stands for the address of a creation that did not succeed.
const UNCREATED: Address = Address([0xee; 20]);

/// Two independent expectations that contradict each other.
#[derive(Debug)]
pub struct Conflict(pub String);

impl fmt::Display for Conflict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the pinned value contradicts the model: {}", self.0)
    }
}

impl std::error::Error for Conflict {}

/// A scenario with its model and the model's current state.
pub struct Model {
    d: Deployments,
    kinds: BTreeMap<String, world::Kind>,
    world: World,
    /// Hand-derived expectations by step.
    pins: BTreeMap<usize, Expect>,
}

impl Model {
    /// The model of `case`'s scenario `text`. Fails unless the scenario's contracts are the case's components.
    pub fn new(case: &Case, text: &str) -> Result<Model> {
        let d = Deployments::parse(text)?;
        for (name, set) in &d.contracts {
            ensure!(name == set && case.components.contains_key(name), "`contract {name} {set}` names no component");
        }
        let mut kinds = BTreeMap::new();
        for (name, c) in &case.components {
            ensure!(d.set(name).is_some(), "the scenario does not declare component `{name}`");
            let oracle = Oracle::parse(c.oracle.as_deref().context("a scenario component needs an `oracle`")?)?;
            kinds.insert(name.clone(), world::Kind::of(&oracle).with_context(|| name.clone())?);
        }
        let mut pins = BTreeMap::new();
        for p in &case.pins {
            let matches: Vec<usize> =
                d.steps.iter().enumerate().filter(|(_, l)| l.text == p.line).map(|(i, _)| i).collect();
            let step = match (p.occurrence, matches.as_slice()) {
                (None, [only]) => *only,
                (Some(n), all) if n < all.len() => all[n],
                _ => bail!("pin `{}` matches {} steps; name one with `occurrence`", p.line, matches.len()),
            };
            let deploys = matches!(d.steps[step].kind, LineKind::Deploy(_));
            ensure!(!deploys || !p.expect.states_created_code(), "pin `{}`: {CREATED_CODE}", p.line);
            ensure!(pins.insert(step, p.expect.clone()).is_none(), "`{}` is pinned twice", p.line);
        }
        Ok(Model { d, kinds, world: World::default(), pins })
    }

    pub fn accounts(&self) -> Vec<(String, Address)> {
        self.d.accounts.clone()
    }

    pub fn len(&self) -> usize {
        self.d.steps.len()
    }

    fn line(&self, i: usize) -> &Line {
        &self.d.steps[i]
    }

    /// Step `i`'s transaction, with each contract name standing for its current deployment.
    pub fn message(&self, i: usize, env: &Env) -> Result<Message> {
        let line = self.line(i);
        let deployed = |n: &str| env.current.get(n).copied();
        let (kind, data) = match &line.kind {
            LineKind::Deploy(creation) => {
                let constructor = self.kinds[&line.contract].constructor();
                (Kind::Deploy, self.d.creation_args(creation, constructor, &deployed)?)
            }
            LineKind::Call(words) => {
                let action = self.d.action(words, &deployed)?;
                (Kind::Call, action.calldata().expect("a call has calldata"))
            }
        };
        let (label, component) = (line.text.clone(), line.contract.clone());
        Ok(Message { label, kind, component, from: line.sender, value: line.value, data, becomes: None })
    }

    /// Advances the model over step `i` and returns what it and any pin expect. `created` is the address of a
    /// creation that succeeded on the node.
    pub fn expected(
        &mut self,
        i: usize,
        m: &Message,
        created: Option<Address>,
        env: &Env,
    ) -> Result<Vec<(&'static str, Expected)>> {
        let line = self.line(i);
        let next = match &line.kind {
            LineKind::Deploy(_) => {
                self.world.deploy(self.kinds[&m.component], created.unwrap_or(UNCREATED), &m.data, m.value)
            }
            LineKind::Call(words) => {
                let action = self.d.action(words, &|n| env.current.get(n).copied())?;
                self.world.call(env.current[&m.component], m.from, &action, m.value)?
            }
        };
        // What a revert shows, until a success fills it in. No step of a scenario is meant to exhaust the gas of a
        // contract that it calls.
        let mut want = Expected {
            success: next.is_some(),
            halts: Some(vec![]),
            output: Some(vec![]),
            logs: Some(vec![]),
            writes: Some(BTreeMap::new()),
            ..Expected::default()
        };
        if let Some((world, out)) = next {
            want.output = (m.kind == Kind::Call).then_some(out.output);
            let log =
                |(address, l): (Address, crate::oracle::ExpectedLog)| Log { address, topics: l.topics, data: l.data };
            want.logs = Some(out.logs.into_iter().map(log).collect());
            // A contract that wrote nothing is absent, as in the observation.
            want.writes = Some(out.writes.into_iter().filter(|(_, slots)| !slots.is_empty()).collect());
            if m.kind == Kind::Call || created.is_some() {
                self.world = world;
            }
        }
        self.world.invariant().map_err(|e| Conflict(format!("the model breaks its own invariant: {e}")))?;
        let mut parties = env.accounts.clone();
        parties.extend(env.current.iter().map(|(n, a)| (n.clone(), *a)));
        for (name, at) in &env.current {
            for (what, slot, v) in self.world.positions(at, &parties) {
                want.storage.push((format!("{name}.{what}"), *at, slot, to_word(&v)));
            }
            for (what, data, v) in self.world.getters(at, &parties) {
                want.views.push((format!("{name}.{what}"), *at, data, v));
            }
            want.balances.push((name.clone(), *at, 0));
        }
        let Some(pin) = self.pins.get(&i) else { return Ok(vec![("model", want)]) };
        let pinned = pinned(pin, m.kind, env)?;
        check_pin(&pinned, &want)?;
        Ok(vec![("model", want), ("pin", pinned)])
    }
}

/// What `pin` states. Unlike a step's expectation, it leaves open every field that it does not name.
fn pinned(pin: &Expect, kind: Kind, env: &Env) -> Result<Expected> {
    let mut want = encoded(pin, kind, env)?;
    if pin.logs.is_none() {
        want.logs = None;
    }
    if !pin.states_data() {
        want.output = None;
    }
    Ok(want)
}

/// Fails with a `Conflict` if `pin` contradicts what the model says about the same observation.
fn check_pin(pin: &Expected, model: &Expected) -> Result<()> {
    let conflict = |what: &str, pin: String, model: String| {
        if pin == model {
            Ok(())
        } else {
            Err(Conflict(format!("{what} is pinned to {pin}, but the model says {model}")))
        }
    };
    conflict("success", pin.success.to_string(), model.success.to_string())?;
    if let (Some(p), Some(m)) = (&pin.halts, &model.halts) {
        conflict("the list of halts", format!("{p:?}"), format!("{m:?}"))?;
    }
    if let (Some(p), Some(m)) = (&pin.output, &model.output) {
        conflict("the output", hex_of(p), hex_of(m))?;
    }
    if let (Some(p), Some(m)) = (&pin.logs, &model.logs) {
        conflict("the log list", format!("{p:?}"), format!("{m:?}"))?;
    }
    for (what, at, slot, want) in &pin.storage {
        if let Some((_, _, _, m)) = model.storage.iter().find(|(_, a, s, _)| (a, s) == (at, slot)) {
            conflict(what, hex_of(want), hex_of(m))?;
        }
    }
    let shown = |v: &Option<Vec<u8>>| v.as_ref().map_or_else(|| "an empty revert".to_owned(), |data| hex_of(data));
    for (what, at, data, want) in &pin.views {
        if let Some((_, _, _, m)) = model.views.iter().find(|(_, a, d, _)| (a, d) == (at, data)) {
            conflict(what, shown(want), shown(m))?;
        }
    }
    for (what, at, want) in &pin.balances {
        if let Some((_, _, m)) = model.balances.iter().find(|(_, a, _)| a == at) {
            conflict(&format!("the balance of {what}"), want.to_string(), m.to_string())?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::*;

    #[test]
    fn every_field_of_a_pin_is_held_against_the_model() {
        let at = Address([1; 20]);
        let mut env = Env::new(vec![]);
        env.deployed("P", at, true, true);
        let conflict = |pin: Value, model: &Expected| {
            let pin: Expect = serde_json::from_value(pin).unwrap();
            check_pin(&pinned(&pin, Kind::Call, &env).unwrap(), model).err().map(|e| e.to_string()).unwrap_or_default()
        };
        // The model reverts with empty data, as the pool does.
        let model = Expected { output: Some(vec![]), logs: Some(vec![]), ..Expected::default() };
        for (field, value) in [
            ("panic", json!("0x11")),
            ("reason", json!("no")),
            ("error", json!({ "signature": "E()" })),
            ("output", json!("0x01")),
        ] {
            let found = conflict(json!({ "status": "revert", field: value }), &model);
            assert!(found.contains("the output is pinned to"), "{field}: {found}");
        }
        assert_eq!(conflict(json!({ "status": "revert" }), &model), "");
        assert_eq!(conflict(json!({ "status": "revert", "output": "0x" }), &model), "");
        assert!(conflict(json!({}), &model).contains("success is pinned to true"));
        let model = Expected { success: true, balances: vec![("P".to_owned(), at, 0)], ..Expected::default() };
        assert!(conflict(json!({ "balances": { "P": "1" } }), &model).contains("the balance of P"));
        // An open field stays open.
        let model = Expected { success: true, output: Some(vec![1]), ..Expected::default() };
        assert_eq!(conflict(json!({}), &model), "");
    }
}
