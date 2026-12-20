//! Pure contracts on the pinned solc, from the fixtures and without Rattle: the runtime bytes that RFC 0005
//! proves (`real-counter`, `add_two`).
//!
//! Every test here needs `RATTLE_EVM_SOLC` and `RATTLE_EVM_ANVIL` and is ignored by default.

mod common;

use std::path::Path;

use common::{publish, tools};
use rattle_evm::artifacts;

/// The decoded bytes of a published `runtime.hex`.
fn runtime(dir: &Path) -> Vec<u8> {
    let text = std::fs::read_to_string(dir.join("runtime.hex")).unwrap();
    hex::decode(text.trim().trim_start_matches("0x")).unwrap()
}

/// RFC 0005 proves these exact 81-byte runtimes. The digests are those its "starting observations" table
/// records: SHA-256 of the decoded runtime bytes, not of `runtime.hex`. A solc or dispatcher change that
/// moves one byte fails here instead of only as a failed binding in `verification/check.sh`.
#[test]
#[ignore = "needs the pinned solc and Anvil in RATTLE_EVM_SOLC and RATTLE_EVM_ANVIL"]
fn proved_runtimes_are_unchanged() {
    let (solc, _) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let cases = [
        ("real-counter", "5672c006032b7c6e0d0e930af3d74a27fbafd01b6b3bf1c0ecec9324503849c2"),
        ("add_two", "907a23dc3c64d527a4e01e5505c66c4bf8edee25ebe93f13348179f7a1458eae"),
    ];
    for (fixture, digest) in cases {
        let dir = publish(&tmp.path().join(fixture), &solc, fixture, None);
        let bytes = runtime(&dir);
        assert_eq!(bytes.len(), 81, "{fixture}: 0x{}", hex::encode(&bytes));
        assert_eq!(artifacts::sha256_hex(&bytes), digest, "{fixture}: 0x{}", hex::encode(&bytes));
    }
}
