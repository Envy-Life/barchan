//! Wall time of a command's stages (RFC 0031), reported in its JSON result and never in published artifacts, which
//! must depend only on the sources.

use std::time::Instant;

use serde_json::{Map, Value};

/// Consecutive laps since `start`. Each ends where the next begins, so they add up to the total.
#[derive(Debug, Clone)]
pub struct Timings {
    start: Instant,
    last: Instant,
    laps: Vec<(&'static str, f64)>,
}

impl Timings {
    pub fn start() -> Self {
        let now = Instant::now();
        Self { start: now, last: now, laps: vec![] }
    }

    /// Ends the current lap and names it.
    pub fn lap(&mut self, name: &'static str) {
        let now = Instant::now();
        self.laps.push((name, (now - self.last).as_secs_f64()));
        self.last = now;
    }

    /// Seconds per lap in order, then `total`, each to the millisecond.
    pub fn json(&self) -> Value {
        let total = ("total", (self.last - self.start).as_secs_f64());
        let seconds = |s: f64| Value::from((s * 1000.0).round() / 1000.0);
        let laps: Map<String, Value> =
            self.laps.iter().chain([&total]).map(|(name, s)| ((*name).to_owned(), seconds(*s))).collect();
        Value::Object(laps)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn laps_keep_their_order_and_add_up() {
        let mut t = Timings::start();
        for name in ["prepare", "source_proof"] {
            std::thread::sleep(std::time::Duration::from_millis(3));
            t.lap(name);
        }
        let json = t.json();
        let keys: Vec<&String> = json.as_object().unwrap().keys().collect();
        assert_eq!(keys, ["prepare", "source_proof", "total"]);
        let s = |k: &str| json[k].as_f64().unwrap();
        assert!(s("prepare") >= 0.003);
        assert!((s("prepare") + s("source_proof") - s("total")).abs() < 0.002, "{json}");
    }
}
