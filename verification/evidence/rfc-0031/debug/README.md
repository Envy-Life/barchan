# RFC 0031: from a failing Foundry test to the callee's expression

`barchan debug` on [`examples/foundry-nested-debug`](../../../../examples/foundry-nested-debug/README.md), from `forge test --debug --dump`, in both solc profiles. The builds are of programs without items, so no Rattle proof is involved. [`run.sh`](run.sh) makes every file here in a new directory in about ten seconds. The example fixes every address and value, so a new run gives the same files:

```bash
cargo build --locked && eval "$(scripts/setup-toolchain.sh --env)"
verification/evidence/rfc-0031/debug/run.sh "$PWD/../traces" && diff -r "$PWD/../traces" verification/evidence/rfc-0031/debug
```

`diff` then lists only `README.md` and `run.sh`. `exits.tsv` has the exit code of each command. `WORK` stands for the run's directory.

| File, for `default` and `optimized` | Shows |
| --- | --- |
| `*-throughBarchan.txt`, `.json` | test → `Router` → `Vault`, which fails at `amount - fee`, line 6 of `vault/fees.barchan`, a file that `Vault` imports. The operands are 7 and 8 |
| `*-throughSolidity.txt` | the same failure, called from the Solidity contract `Desk` |
| `*-caught.txt` | the test catches the revert and then fails its own `require`. The vault's failure is listed apart |
| `*-control-moved-not-rebuilt.txt` | the expression moved and the old build stayed: refused, exit 11 |
| `*-control-moved-and-rebuilt.txt` | after a build, the same trace leads to line 8 |
| `*-control-other-build.txt` | a build of a `Vault` with another `Fees.net`: refused, exit 11, with the first instruction that differs |

`tests/debug.rs` checks these and the other causes. It finds each expected place by its text in the source.
