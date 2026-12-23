# RFC 0033: a second author's log, part 2

Another author, who had not read the prover or the [first log](rfc-0033-second-author.md), wrote three programs for [PROOF1](rfcs/0033-proof.md#proof1--general-computation) against the verifier frozen at `5e16582`. The first versions were committed before any proof was tried. Nothing under `verification/`, `src/` or `scripts/` changed.

- [`box_office`](../rattle/examples/box_office): seat prices. A shared helper, branches, overflow, division by an argument, and guards for `address`, `bool`, an enum and narrow integers.
- [`stake_ledger`](../rattle/examples/stake_ledger): a staking ledger with an admin and an operator, a pause, two summed mappings, two invariants and seven events.
- [`lockers`](../rattle/examples/lockers): chosen to strain the prover. Rentals packed into one word, a signed two-key mapping, `bytes4` tags, signed division and a 16-step loop with branches.

## Results

| Build | First attempt | Final | Search | Check | Peak memory |
| --- | --- | --- | --- | --- | --- |
| `box_office` default | `PROOF_DIFFERS` in `refund` | proved, contract changed | 1 s | 23 s | 2.3 GB |
| `box_office` optimized | the same | proved, contract changed | 1 s | 22 s | 2.2 GB |
| `stake_ledger` default | **proved** | proved | 0 s | 30 s | 2.2 GB |
| `stake_ledger` optimized | **proved** | proved | 0 s | 28 s | 2.1 GB |
| `lockers` default | `SPEC_INVALID` at `**` | proved, `SPEC` and contract changed | 2 s | 172 s | 4.8 GB |
| `lockers` optimized | the same, then no answer in 11 minutes | proved, `SPEC` and contract changed | 2 s | 162 s | 4.7 GB |

`box_office` was checked with one job and the others with two, on a shared machine under heavy load, so the check times are rough. Peak memory is that of the largest process, from the report.

## What failed first

**`box_office`: a limit of the prover.** The contract said `if cancelled || notice >= 48`, where `cancelled` is a `bool` argument:

```text
MISMATCH PROOF_DIFFERS: refund: the returned data. They could not be shown equal, and 58 trial transactions found no difference
```

The path it printed cannot happen: it has both `(1 | arg2) = 0` and `arg2 - 1 = 0`. No wording of the `SPEC` helped, so the contract now says `cancelled == true || notice >= 48`. That is a change of design for the prover's sake. The `SPEC` did not change.

**`lockers`: a mistake in the `SPEC`, and unclear documentation.** It took digit `i` as `number / 16 ** i % 16`:

```text
MISMATCH SPEC_INVALID: line 83: `**` needs two numbers
```

The message is right, but the guide says that `repeat` runs its block "for `i` = 0, 1, 2, 3", which reads as if `i` were a number there. The `SPEC` now divides a `var` by 16 in each step. With that alone the default build proves, in 288 s of checking.

**`lockers`: two more limits, in the optimized build only.** The search did not end. After 11 minutes it held 7.4 GB, and I stopped it. Every entry point but `card`, the check of 16 digits, proves in under a second. The cause is `digit *= 2`: the optimizer folds the doubling into the mask, which becomes `0x1e` (limit 4). With two digits instead of 16, the answer comes at once, as `PROOF_DIFFERS`. The contract now says `digit += digit`, which proves in both profiles. That too is a change of design for the prover's sake.

## Limits, with the smallest example

The guide lists none of these. The first three hold in both profiles.

1. **`&&` and `||` over a `bool` read from calldata or storage.** This does not prove, nor does `&&`, two `bool` arguments, `require(a || …)`, or a `bool` field:

   ```text
   fn f(a: bool, n: uint32) external pure -> uint256 { return a || n >= 48 ? 1 : 0; }
   call f(a: bool, n: uint32) -> (uint256) { return a == 1 || n >= 48 }
   ```

   `a == true || n >= 48`, `!a || n >= 48`, `a == b` and separate `if` statements prove. This is ordinary code, so authors will meet it early.

2. **A repeated division under `%`.** `x / 10 / 10 % 10` in the `SPEC` is not recognized as the code's `x / 100 % 10`, though `x / 10 / 10` is recognized as `x / 100`. So a loop that shifts by `4 * i` does not prove against a `SPEC` that divides a `var` by 16, from three steps on. It proves if both sides are written the same way:

   ```text
   fn f(x: uint64) external pure -> uint64 { return x / 100 % 10; }
   call f(x: uint64) -> (uint64) { return x / 10 / 10 % 10 }
   ```

3. **The size of a product plus a remainder term.** With `uint128` factors and a `uint64` divisor, `(a * b + c - 1) / c` always fits a word, but fails with `SPEC_INVALID: f: a value that is not a word`. `a * b / c` plus 1 when there is a remainder proves.

4. **A mask that does not start at bit 0.** This proves in the default profile but not in the optimized one, where the bytes compute `(x >> 3) & 0x1e`. Written that way in the source, it fails in both:

   ```text
   fn f(x: uint64) external pure -> uint64 { return ((x >> 4) & 0xf) * 2; }
   call f(x: uint64) -> (uint64) { return 2 * (x / 16 % 16) }
   ```

   `d + d` and `d * 3` prove. A `SPEC` with `band(x / 8, 30)` proves the optimized build, but then fails on the default one.

5. **A search that does not stop.** The guide says that `PROOF_EXHAUSTED` takes about ten seconds. The 16-digit loop above, in the optimized build, ran for 11 minutes without it. With 10 and 12 digits the answer took 12 and 18 s.

## Messages and documentation

- `a value that is not a word` does not say which value or line, and states as a fact what the search only could not show.
- The conditions of a path start with one line for each selector that was ruled out, before those that matter.
- A path that cannot happen is printed like any other.
- `spec.sh` plans for almost 4 GB for each part. One process took up to 5.0 GB for `lockers`.

## Controls

- **Another build's proof.** The saved proof of the default `stake_ledger` is refused for the optimized one: `PROOF_RUNTIME: the proof is for other runtime bytes`. The saved proof of the default `box_office` replays on its own build.
- **One changed line.** `amount < held` for `amount <= held` in `unbond` fails in `unbond`, and `idle[caller] += amount` for `idle[who] += amount` fails in `deposit`, each in both profiles, with a transaction that shows the difference. The other entry points are listed as proved.
- **On Anvil.** 120 comparisons for each profile, with expected results worked out by hand: returned data, `Panic` and empty reverts, logs, storage read back after a revert, short calldata, unknown selectors and sent value. None differed. They sample; they do not prove.

Not checked: `barchan evidence` and `verify` for these programs, and `verification/spec-replay.sh`, whose list of examples does not include them.

## Follow-up, 2026-12-23

The verifier changed after this log. `box_office` and `lockers` have their first designs back, `cancelled || notice >= 48` and `digit *= 2`, and all three programs prove in both profiles. No `SPEC` changed.

| Limit | Now |
| --- | --- |
| 1. `bool` in `&&` and `\|\|` | Gone. `and` and `or` of words that are known to be at most 1 are those of truth values. That covers arguments, fields, `!` and nested conditions. |
| 2. `x / 10 / 10 % 10` | Gone. A quotient of a quotient is one quotient, also under `%`. |
| 3. `(a * b + c - 1) / c` | Gone. |
| 4. A mask that does not start at bit 0 | Gone for a mask whose ones are contiguous, or whose zeros are. |
| 5. A search that does not stop | Gone. The search counts its steps and ends with `PROOF_EXHAUSTED` at a fixed number of them. |

Each rule has a soundness proof, and [`spec-mutants.sh`](../verification/spec-mutants.sh) runs an example of each limit in both profiles, with a wrong `SPEC` beside it.

With the mask rule switched off, the optimized 16-digit loop, which ran for 11 minutes and held 7.4 GB, ends after 9 s and 0.7 GB. Its answer is `PROOF_DIFFERS` for `card`, not `PROOF_EXHAUSTED`: it meets a path it cannot prove before it reaches the limit. The slowest failing search we found, a longer digit loop, took 14 to 35 s, depending on the load, and 0.7 GB.

Results with the first designs, one checking job each, on a shared machine:

| Build | Search | Check | Peak memory |
| --- | --- | --- | --- |
| `box_office` default, optimized | under 1 s | 15 s, 15 s | 2.3 GB |
| `stake_ledger` default, optimized | under 1 s | 11 s, 11 s | 2.1 GB |
| `lockers` default, optimized | 1 s | 253 s, 244 s | 5.0 GB, 4.9 GB |

What remains:

- `16 ** i` with the `i` of a `repeat` is still an error. The guide now says so.
- A mask with gaps, such as `x & 0x55`, proves only against the same mask in `band`.
- A path that cannot happen is still printed like any other.
- The kernel's check has no limit of its own, and `spec.sh` still plans for almost 4 GB for each part.
- The search for a transaction that shows a difference tries few values. It can miss a wrong bit in the middle of a `uint256`, and then the message is "could not be shown equal".

`verification/spec-replay.sh` now has scenarios for all three programs. Both profiles agree with their `SPEC` on every step.

A value that might not fit a word is now printed in the message, and a path no longer starts with the selectors that were ruled out.
