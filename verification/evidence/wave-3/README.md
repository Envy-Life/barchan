# Wave 3 evidence (RFC 0017)

One run of every check on one revision, with the digest of every artifact it published. `scripts/evidence-report.sh` produced every file here except this README. A rerun on the same revision writes the same `summary.tsv` and `digests.tsv`, and a `revision.txt` that differs only in its date. Timings appear only in the logs, which are not published.

| | |
| --- | --- |
| Revision checked | `475d43e` (clean tree `2f7a27f`). A rebase later gave the same tree the commit `cd1e885`, so `revision.txt` names the original. The next commit changes only this directory |
| Rattle | `3237c149`, compiler hash `178810e5606b0129` |
| Tools | solc 0.8.30 (Cancun, optimizer off), Anvil 1.5.1, Bazel 9.3.1, Lean 4.33.1 |
| Files | [`summary.tsv`](summary.tsv) one line per check, with the counts that this README cites (`$OUT` is the output root), [`digests.tsv`](digests.tsv) the SHA-256 of every published file, [`revision.txt`](revision.txt) |

```sh
eval "$(scripts/setup-toolchain.sh --env)"
scripts/evidence-report.sh "$(mktemp -d)/wave-3" --failure-cases   # run alone: see the script's header
```

**Result: 34 of 34 checks passed.** No check was skipped. GitHub CI runs the translator suite and the Lean checks on each pushed revision of the PRs; this report is the local run.

## What each layer showed

Each layer answers a different question. A pass in one layer says nothing about the others.

| Layer | What ran | Result |
| --- | --- | --- |
| Rattle source and guard proofs | `rattle-evm test` on all 19 examples | Every crate theorem and every guard theorem passed. `word_math` proved 4 functions, with 4, 8, 1 and 10 admitted paths. `managed_token` proved 4 items. |
| Exporter bound to checked MIR | Each build exports from the MIR that `rattle verdict --mir` checked. It requires every item of the crate's `.rtm` to equal the verdict's copy byte for byte. | All 19 builds passed. `build.json` records the verified MIR, the harness theorem and the `.rtm` digests, and the `build-json-binding` check requires them in every build. The substitution cases below fail. |
| Host run | Rattle's interpreter on admitted inputs | Pure and word plans only: 13 examples. The 6 stateful plans have no host run. |
| EVM matrix (sampled) | Loopback Anvil against independent models | 0 failures. Counts are per example, below. |
| Exact-byte theorems | `verification/check.sh` on translated and proved `counter` and `add_two`, and `mutants.sh` | All four bind and check. `mutants.sh` reported 26 `ok` lines: 24 negative controls fail as expected and the 2 unmodified directories prove. These are still the only runtimes with theorems. |
| Rejections | `scripts/failure-cases.sh` | 39 PASS, 0 FAIL. `rattle/COMPILER_HASH` was restored. |
| Translator | `cargo fmt`, `clippy -D warnings`, `cargo test`, `cargo test -- --ignored`, `shellcheck` | 142 tests passed, then 27 ignored tests with solc and Anvil passed, including every mutant matrix. Clean. |

| Example | Rattle proofs passed | EVM matrix | `runtime.hex` SHA-256 (first 16) |
| --- | --- | --- | --- |
| `counter` | 2 | 13 passed | `72049856d636bd63` |
| `add_two` | 2 | 13 passed | `d6689d3cf29bb422` |
| `steps` | 3 | 22 passed | `a0e8dbf9de189e95` |
| `stored_counter` | 2 | 13 passed | `c459ad7b3fc74903` |
| `stored_add_two` | 2 | 14 passed | `3180a2f7746c21ce` |
| `caller_a` | 2 | 33 passed | `a40241ac25a921af` |
| `caller_b` | 2 | 33 passed | `e94cefd6f2cc66d9` |
| `quote` | 2 | 13 passed | `cafc0fd4cda11858` |
| `quote_alt` | 2 | 13 passed | `be641bedf028a8d1` |
| `balance_math` | 3 | 16 passed | `4dc011bf4f13496e` |
| `balance_math_alt` | 3 | 16 passed | `3a0b80e0bd8a568f` |
| `ledger` | 3 | 384 passed | `a16fa46d4381747f` |
| `ledger_alt` | 3 | 384 passed | `9ebab02fe6ae8dab` |
| `token` | 3 | 36969 passed | `40f6cb5c8dc7d118` |
| `token_alt` | 3 | 36969 passed | `d54eeb9ab55bc696` |
| `word_math` | 5 | 28 passed | `7fb4194a8aeca7ef` |
| `word_math_alt` | 5 | 28 passed | `43cdf35365d70fa5` |
| `managed_token` | 5 | 46884 passed | `7ef56e2490d904e2` |
| `managed_token_alt` | 5 | 46884 passed | `9a2a011f38d51fb7` |

## Acceptance tests

- **Authoring: met.** `ledger`, `ledger_alt`, `token` and `token_alt` are declared in `CONTRACT`. Their published `EVM.json` is byte-identical to the former hand-written file, and `tests/declare.rs` checks this. The two token layouts differ only in their roots and compile to different runtimes. `src/declare.rs` rejects duplicate, unknown and ambiguous names and literals, giving line and column and naming the other declaration. A crate with both files is rejected. `failure-cases.sh` shows a broken `CONTRACT` leaves the last good build unchanged.
- **Arithmetic: met, with a narrower divisor.** `mul_words` multiplies two `uint256` values and `div_words` divides a `uint256` by a `uint64`. Their contracts and guards are proved. They are called from nested arms of `choose`, and `VECTORS` cover M × 1, M × 2, 7 / 2 = 3, division by zero, both failures in unselected arms, limb and half-limb boundaries and seeds, all against `BigUint` models. **Gap:** a `uint256` divisor stays open, because Rattle has no loops and long division exceeds the 64-path guard predicate.
- **Managed token: met on sampled histories.** The RFC rows, the ERC-20 scenarios and two seeded 256-call histories run on both layouts. After every step the runner compares balances, supply, owner, minters, allowances, raw storage, exact writes and logs with `src/oracle/managed.rs`. A failed call must revert with no logs and no change. The runner also checks that the runtime's balances over the named accounts and every address a transfer event named sum to its `totalSupply`; it does the same for `ledger` and `token`. Thirteen mutant runtimes are rejected, including the two arithmetic traps and three that drop or misdirect an authorization check.
- **Evidence: met.** Substituted MIR is rejected in both directions, and so is a harness over another crate. The binding is described in `rattle/defs.bzl`, `rattle/export/src/main.rt` and the [RFC index](../../../docs/rfcs/README.md). The `runtime-proofs` CI job runs `check.sh` and `mutants.sh` on pinned Lean. It passes locally and on GitHub.

## Unchanged artifacts

The original 15 examples were also built from `origin/main` (`9662d62`) into a fresh root. For each one, `abi.json`, `<crate>.yul`, `creation.hex`, `runtime.hex`, `mir.txt` and, where present, `EVM.json` were compared with this run: **85 of 85 files are byte-identical.** The script does not run this comparison. It was run by hand, in a separate checkout because Bazel generates packages inside it:

```sh
git worktree add ../rattle-evm-base 9662d62 && cd ../rattle-evm-base
git submodule update --init --recursive && eval "$(scripts/setup-toolchain.sh --env)" && cargo build --locked
base=$(mktemp -d)
for e in counter add_two steps stored_counter stored_add_two caller_a caller_b quote quote_alt \
    balance_math balance_math_alt ledger ledger_alt token token_alt; do
  target/debug/rattle-evm build "rattle/examples/$e" --out "$base"
done
for f in "$base"/*/*; do   # OUT is the report's output root
  n=${f#"$base"/}; [ "${n##*/}" = build.json ] && continue
  if cmp -s "$f" "$OUT/artifacts/$n"; then echo "same $n"; else echo "differs $n"; fi
done | cut -d' ' -f1 | sort | uniq -c
```
 Their `build.json` files differ by design. They list `CONTRACT` for the four declared crates, and they record the verified MIR, the harness and the `.rtm`. The five real export fixtures still match fresh exports.

## Assumptions and gaps

- **Still trusted:**
  - Bazel's wiring from sources to the theorem file.
  - Rattle's front end, its verdict and its MIR writer.
  - The unproved exporter: decoding, finding the crate, comparing and printing.
  - The translator, solc and the EVM.
  - Nothing proves the generated Yul implements the checked MIR, except for the two Lean runtimes.
- **Sampled, not proved:**
  - Every EVM matrix above, including the managed token's supply invariant.
  - A proof covering every managed-token history is open.
  - `word_math` has no runtime theorem.
- **Narrower than asked:** division takes a `uint64` divisor.
- **Scope limits:**
  - Nested branches and calls are supported only in word-profile functions.
  - Calls must be acyclic, between functions of one export.
  - Ownership cannot be transferred, and there are no general roles.
- **Not run:**
  - Rattle proofs and the Anvil matrices in GitHub CI, which runs only the translator suite and the Lean checks.
  - A cold Bazel cache. Most proofs here were incremental on warm caches. The new examples' first builds ran cold in their own checkouts.
