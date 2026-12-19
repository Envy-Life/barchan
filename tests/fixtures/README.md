# MIR export fixtures

These files are in the adapter's export format, schema `rattle-evm-mir 2`, which `src/mir/export.rs` documents.

| File | Provenance |
|---|---|
| `real-counter.txt` | A **real export** of `rattle/examples/counter` by `rattle/export` from the pinned compiler (compiler hash `178810e5606b0129`): `bazel build //examples/counter:evm` in `rattle/`, then `bazel-bin/examples/counter/evm.txt`. Regenerate it when the format, the exporter or the Rattle pin changes. |
| `counter.txt`, `add_two.txt`, `wrapping.txt`, `call.txt`, `steps.txt` | **Hand-written** parser and translator inputs. The compiler hash is a placeholder, and the item ids are computed with Rattle's FNV scheme. `steps.txt` has two functions; a real export of `rattle/examples/steps` has the same operations plus MIR's scratch locals. |

Only the real export shows that the adapter and the translator agree. The hand-written files are not `.rtm` output and do not satisfy the RFC's "a real `.rtm` fixture drives code generation" criterion.
