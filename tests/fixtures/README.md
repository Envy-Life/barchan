# Test fixtures

Every fixture is one of three kinds. Keep the kind visible in its file name or its directory's README, because each supports a different claim.

- **Real exports** (`real-*.txt`) came from the pinned Rattle through `rattle/export`. Their header records the compiler hash, and their README gives the command that produced them. Only a real export shows that the exporter and the translator agree. Regenerate them when the format, the exporter or the Rattle pin changes.
- **Synthetic inputs** are hand-written, or derived from a real export by a named textual edit in the test. They exercise the parser and the translator on cases Rattle does not produce, and show nothing about the exporter.
- **Independent expectations** are not compiler output: a Solidity reference, values recorded with solc or `cast`, or a snapshot of output that was reviewed once and must not change silently. Snapshots are rewritten only by `BARCHAN_BLESS=1 cargo test --locked --test <name>` for a deliberate, explained change.

| Directory | Kind | Used by |
| --- | --- | --- |
| this directory | Real `real-counter.txt`; synthetic `counter.txt`, `add_two.txt`, `wrapping.txt`, `call.txt`, `steps.txt` (below) | `tests/translator.rs`, `verification/` |
| [`arithmetic/`](arithmetic/README.md) | Real `mir 3` exports of `quote` and `quote_alt`, and edits of them (RFC 0004) | `tests/arithmetic.rs` |
| `benchmark/` | Independent: `AccessHarness.sol`, a hand-written Solidity contract that makes one call twice in a transaction and measures each. The same bytes measure both sides (RFC 0032) | `tests/benchmark.rs`, `scripts/evidence-report.sh` |
| [`caller/`](caller/README.md) | The forwarder contract's provenance (RFC 0003) | `tests/caller.rs` |
| [`contract/`](contract/README.md) | Real `mir 4` exports of `balance_math` and `balance_math_alt`, and edits of them (RFC 0010) | `tests/contract.rs` |
| [`diagnostics/`](diagnostics/README.md) | Real output of failed Rattle builds, with the sources that failed (RFC 0031) | `tests/blame.rs` |
| [`external/`](external/README.md) | Synthetic: a hand-written plan and a token-like callee in Yul for external calls (RFC 0018) | `tests/external.rs` |
| [`declare/`](declare/README.md) | Snapshots: the hand-written plans the declared crates replaced, and in `published/` the plans the other declared crates publish (RFC 0017) | `tests/declare.rs` |
| [`lang/`](lang/README.md) | A real export of `batch_lib` and the record of a real proof, and independent expectations: Solidity peers of the programs (RFC 0030) | `tests/lang_*.rs` |
| [`managed/`](managed/README.md) | A real export of `managed_token` (RFC 0017) | `tests/managed.rs` |
| [`pool/`](pool/README.md) | A real export of the pool's items and the first phase's pure plan over it, and independent expectations: a Solidity reference pool and a misbehaving token (RFC 0018) | `tests/pool.rs`, `tests/pool_math.rs` |
| `pure/` | Snapshots of the pure contracts' Yul and ABI (below) | `tests/pure_output.rs` |
| `source_map/` | A real `mir 5` export of `lowering.rt`, one function for each construct that source locations must follow (RFC 0031). It was made before the Barchan rename, and its first two lines were then edited to the names of today | `tests/source_map.rs` |
| `stateful/` | Independent: `Layout.sol` and the slots solc gives it (`layout.txt`), and the hand-written probe contract `Probe.yul` (RFC 0006) | `tests/stateful.rs` |
| [`token/`](token/README.md) | A real export of `token`, and independent expectations: the Solidity reference token, the selectors and topics recorded with `cast`, and sequences (RFC 0007) | `tests/token.rs` |
| [`vault/`](vault/README.md) | A real export of the vault's items, and an independent expectation: a Solidity reference vault (RFC 0033) | `tests/vault.rs` |
| [`word_div/`](word_div/README.md) | Real exports of `word_div` and `word_div_alt` (RFC 0018) | `tests/word_div.rs` |
| [`word_math/`](word_math/README.md) | Real `mir 5` exports of `word_math` and `word_math_alt`, and edits of them (RFC 0017) | `tests/word_math.rs` |

## The files in this directory

These files are in the adapter's export format, schema `barchan-mir 2`, which `src/mir/export.rs` documents.

| File | Provenance |
|---|---|
| `real-counter.txt` | A **real export** of `rattle/examples/counter` by `rattle/export` from the pinned compiler (compiler hash `178810e5606b0129`): `bazel build //examples/counter:evm` in `rattle/`, then `bazel-bin/examples/counter/evm.txt`. Regenerate it when the format, the exporter or the Rattle pin changes. |
| `counter.txt`, `add_two.txt`, `wrapping.txt`, `call.txt`, `steps.txt` | **Hand-written** parser and translator inputs. The compiler hash is a placeholder, and the item ids are computed with Rattle's FNV scheme. `steps.txt` has two functions; a real export of `rattle/examples/steps` has the same operations plus MIR's scratch locals. |

Only the real export shows that the adapter and the translator agree. The hand-written files are not `.rtm` output and do not satisfy the RFC's "a real `.rtm` fixture drives code generation" criterion.

`pure/` holds the Yul and ABI that the translator generates from `counter.txt`, `add_two.txt`, `steps.txt` and `real-counter.txt`, captured at `6f3a979` before the RFC 0002 dispatch refactor. `tests/pure_output.rs` keeps the pure output byte-identical for RFC 0005. Rewrite them with `BARCHAN_BLESS=1 cargo test --locked --test pure_output` only for a deliberate change to the pure output.
