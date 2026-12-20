# MIR export fixtures

These files are in the adapter's export format, schema `rattle-evm-mir 2`, which `src/mir/export.rs` documents. Subdirectories have their own provenance: [`arithmetic/`](arithmetic/README.md) holds the real schema 3 exports of `quote` and `quote_alt` (RFC 0004), [`caller/`](caller/README.md) documents the caller fixtures (RFC 0003), [`contract/`](contract/README.md) holds the real schema 4 exports of `balance_math` and `balance_math_alt` (RFC 0010), and [`word_math/`](word_math/README.md) the real schema 5 exports of `word_math` and `word_math_alt` (RFC 0017).

| File | Provenance |
|---|---|
| `real-counter.txt` | A **real export** of `rattle/examples/counter` by `rattle/export` from the pinned compiler (compiler hash `178810e5606b0129`): `bazel build //examples/counter:evm` in `rattle/`, then `bazel-bin/examples/counter/evm.txt`. Regenerate it when the format, the exporter or the Rattle pin changes. |
| `counter.txt`, `add_two.txt`, `wrapping.txt`, `call.txt`, `steps.txt` | **Hand-written** parser and translator inputs. The compiler hash is a placeholder, and the item ids are computed with Rattle's FNV scheme. `steps.txt` has two functions; a real export of `rattle/examples/steps` has the same operations plus MIR's scratch locals. |

Only the real export shows that the adapter and the translator agree. The hand-written files are not `.rtm` output and do not satisfy the RFC's "a real `.rtm` fixture drives code generation" criterion.

`pure/` holds the Yul and ABI that the translator generates from `counter.txt`, `add_two.txt`, `steps.txt` and `real-counter.txt`, captured at `03e04f2` before the RFC 0002 dispatch refactor. `tests/pure_output.rs` keeps the pure output byte-identical for RFC 0005. Rewrite them with `RATTLE_EVM_BLESS=1 cargo test --test pure_output` only for a deliberate change to the pure output.
