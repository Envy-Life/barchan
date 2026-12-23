//! The node requests that only this suite makes.

use std::time::Duration;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use crate::tools::anvil::Node;

/// The `result` of `method`, which is null for a method that answers nothing.
pub fn request(node: &Node, method: &str, params: Value) -> Result<Value> {
    let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(30)).build();
    let body = json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params });
    let answer = agent.post(node.url()).send_json(body).with_context(|| format!("could not send `{method}`"))?;
    result(answer.into_json().with_context(|| format!("invalid JSON from `{method}`"))?)
        .with_context(|| format!("`{method}` failed"))
}

fn result(mut answer: Value) -> Result<Value> {
    ensure!(answer.get("error").is_none() && answer.get("result").is_some(), "the node answered {answer}");
    Ok(answer["result"].take())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_result_is_an_answer() {
        assert_eq!(result(json!({ "id": 1, "result": null })).unwrap(), Value::Null);
        for answer in [json!({ "error": { "message": "no such method" } }), json!({ "id": 1 })] {
            assert!(result(answer.clone()).is_err(), "{answer}");
        }
    }
}
