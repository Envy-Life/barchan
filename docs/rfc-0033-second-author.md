# RFC 0033 · A second author tries the verifier

**Date** 2026-12-23 · **Verifier** frozen at `9170243` · [RFC 0033](rfcs/0033-proof.md) · [Specifications guide](specifications.md)

An agent that did not write the verifier wrote contracts and specifications from [the guide](specifications.md) and [the language definition](language.md) alone. It read no prover code and no existing `SPEC` until the first round was recorded. `verification/` was not changed.

**Result.** In the first round none of ten builds proved. Two causes were mistakes in the specifications, one of them following from a gap in the guide. The rest were limits of the prover, met by ordinary code. After the changes listed below, all five contracts prove in both profiles, with no Lean and no per-contract help. Two of the changes cost the contracts something: a `bytes2` argument became `bytes32`, and the token no longer emits the standard ERC-20 `Transfer` event.

No unsound result was found. Every wrong build and every wrong specification that was tried was refused. One required control did not pass: in the default profile a loop without a bound gives no answer instead of a clear failure ([limit 6](#6-a-loop-past-about-60-steps-stalls-in-the-default-profile)).

**Follow-up, the same day.** Limits 1 to 6 are removed and limit 7 remains. Both committed contracts have their first design back. [What changed](#follow-up-after-this-log) says how. The rest of this page describes the verifier at `9170243` and the contracts as they were then.

## The contracts

| Contract | What it is | Where |
| --- | --- | --- |
| Postage | Stateless, 7 entries, a shared helper that uses a second one, a price table, thresholds, `int128`, `int64`, `int16`, `uint32`, `uint16`, `bool`, `enum`, `address`, `bytes32` | [`rattle/examples/postage`](../rattle/examples/postage) |
| Haulage, Tickets | Two variants with other names, selectors, argument order, widths, thresholds and tables | Not committed |
| GuildToken | A token with a freeze flag, a one percent toll, mint, burn and three founders who may coincide. Invariant: `minted - burned = sum purses` | [`rattle/examples/guild_token`](../rattle/examples/guild_token) |
| Kelp | A variant with another layout, `uint128` balances, a flat fee, and the deployer and one partner as holders | Not committed |

## Attempts

Times are for a search alone, or for `verification/spec.sh` with its kernel checks, on a busy shared machine. "Both" means the default and the optimized profile.

### Round 1, 02:47. Everything as first written

All ten were expected to prove. None did. Each answer took a second or less.

| Contract | Profile | Result | Cause |
| --- | --- | --- | --- |
| Postage | both | `PROOF_DIFFERS` in `zone`, `quote`, `insure`, `label` | Limits 1, 2 and 4 |
| Haulage | both | `SPEC_INVALID: line 10: band is a keyword` | Mistake in the specification: `band` is a function there |
| Tickets | both | `PROOF_DIFFERS` in `row`, `buy`, `hall`, `tip`, `mark` | Limits 1 to 4 |
| GuildToken | default | `PROOF_DIFFERS` in `state`, `transfer`, `transferFrom` | The specification did not say what happens when a stored `bool` or `address` is out of range. Gap in the guide |
| GuildToken | optimized | The same in `state`, and `PROOF_UNSUPPORTED: a load of unknown memory` in `transfer`, `transferFrom`, `mint`, `burn` | The same, and limit 5 |
| Kelp | default | `PROOF_DIFFERS` in every entry that reads a `uint128` balance or allowance | The same gap |
| Kelp | optimized | `CREATION_MISMATCH: the creation code does not end with the runtime` | Limit 5 |

### Round 2, 02:49. Only the specifications change

`require frozen <= 1`, `require warden < 2 ** 160` and `require fronds[to] < 2 ** 128` were added where the contract reads those fields, and `band` was renamed.

| Contract | Profile | Result |
| --- | --- | --- |
| GuildToken, Kelp | default | Prove, 0.2 s each |
| GuildToken, Kelp | optimized | Limit 5, as before |
| Haulage | both | Limits 1, 2 and 4 |

### Round 3, 02:50. The contracts change

**What did not prove, and what replaced it:**

| Contract | Before | After | Why |
| --- | --- | --- | --- |
| Postage | `prefix: bytes2` | `code: bytes32` | Limit 1 |
| Postage | `rate * kilos * 3 / 4`, `price * 2` | `3 * (rate * kilos) / 4`, `2 * price` | Limit 2 for the first; the second for the same reason, without waiting for it to fail |
| Postage | `label` joined the prefix and the class with `<<` and `\|` | `label` returns the first four bytes, or `BULK` | Limit 4 |
| GuildToken | `Transfer(from, to, value)` from the constructor, `mint`, `burn` and twice from `move` | `Founded`, `Minted`, `Burned`, and one `Transfer` that also carries the toll | Limit 5 |

Postage then proved in both profiles in 1.3 s. A token whose `Transfer` came from one shared logging function still failed when optimized, because `solc` copies that function to each caller. Only one `emit` for each event, as in the table, avoided the limit.

### Rounds 4 and 5, 02:50 to 02:51. The variants change the same way

Haulage and Tickets took `bytes32` arguments, wrote literals first and dropped `|`. Tickets used `int248` in place of `int256`. Kelp got one event for each `emit`. GuildToken and Kelp proved in both profiles. Two mistakes in the specifications came up, and both messages were right:

- Haulage: `PROOF_DIFFERS: band: the returned data`, on a path with `arg0 >= 0xffffffff00…00` and `arg0 != 0xffffffff00…00`. With `bytes32` a code can exceed `ffffffff00…`. The contract gives it lane 3 and the specification said 4. This is a real difference, found from the printed path in a minute.
- Tickets: ``SPEC_ABI: `buy(bytes32,uint8,uint8)` returns (uint256) in the build``. A search and replace had damaged the types.

Then everything proved.

### Final proofs, 02:53 to 02:56

`verification/spec.sh --jobs 1`, four at a time. Peak memory of one process was 2.7 GB. The search takes a second, and the kernel checks take the rest.

| Contract | Default | Optimized |
| --- | --- | --- |
| Postage | proved, 9 parts, 64 s | proved, 9 parts, 60 s |
| GuildToken | proved, 13 parts, 57 s | proved, 13 parts, 56 s |
| Haulage | proved, 9 parts, 73 s | proved, 9 parts, 59 s |
| Tickets | proved, 9 parts, 47 s | proved, 9 parts, 42 s |
| Kelp | proved, 9 parts, 59 s | proved, 9 parts, 58 s |

## Controls

Every row is one run of `verification/spec.sh`. Every refusal took at most a second, except where a time is given.

| Control | Result |
| --- | --- |
| Replay the saved proofs of Postage, default and optimized | `proved: Postage (9 parts, replayed in 0 s, checked in 93 s)` and `90 s` |
| Replay the saved proofs of GuildToken, default and optimized | `proved: GuildToken (13 parts, replayed in 0 s, checked in 87 s)` and `82 s` |
| Postage's default proof with the optimized build, and the reverse | `MISMATCH PROOF_RUNTIME: the proof is for other runtime bytes` |
| Exchange `runtime.hex` between the default and optimized Postage builds and refresh every digest, in both directions; for the default build, also with each saved proof | `MISMATCH CREATION_MISMATCH: the creation code does not end with the runtime` |
| Change `kilos > HEAVY_KILOS` to `>=`, rebuild, keep the `SPEC`, both profiles | `MISMATCH PROOF_DIFFERS: quote: the returned data` and the same for `insure`. The path ends with `(arg1 + 999)/1000 - 20 >= 0` and `-(arg1 + 999)/1000 + 20 >= 0`, so exactly 20 kilos |
| Put both hex files of that build into the original's directory and refresh every digest | The same `PROOF_DIFFERS` |
| The changed build with the original's saved proof | `MISMATCH PROOF_RUNTIME: the proof is for other runtime bytes` |
| Change `kilos > 20` to `21` in the `SPEC`, keep the build and the proof | `MISMATCH PROOF_SPEC: the proof is for another specification` |
| GuildToken debits the warden instead of the holder, both profiles | `MISMATCH PROOF_DIFFERS` in `transfer` and `transferFrom` |
| GuildToken debits the spender instead of the holder, both profiles | `MISMATCH PROOF_DIFFERS: transferFrom: the code reverts where the specification returns`. `transfer` is right in this build and is not listed |
| GuildToken's `mint` forgets `minted`, in the contract and in the `SPEC` | `MISMATCH PROOF_INVARIANT: mint: conserved` |

The two wrong debits move the same amounts, so they preserve the supply.

### Unsupported code

`g(x)` returns `two(x)`, and `two` adds 2. Alone it proves in both profiles.

| `f` next to `g` | Default | Optimized |
| --- | --- | --- |
| `for i in 0..n { s = two(s); }` | **No answer in 25 minutes. See limit 6** | `PROOF_EXHAUSTED: f: the budget ran out, as in a loop that nothing bounds`, 4 s |
| A real `CALL` that sends `two(x)` | `PROOF_UNSUPPORTED: f: opcode 90 at byte 79` | `PROOF_UNSUPPORTED: f: opcode 90 at byte 103` |

A program cannot make an external call: the compiler stops at `` `poke` is not a function ``. The `CALL` was therefore written into the generated Yul, compiled with the pinned `solc`, and every digest refreshed. Opcode 90 is `GAS`, which comes just before the call. With a fixed amount of gas the message is `opcode 241`, which is `CALL`.

## Anvil

A disposable Anvil node on loopback, one deployment per build. The expected bytes and logs came from separate Python that implements the rules in words and its own Keccak-256. It uses neither the `SPEC` nor anything from the build except the bytecode.

- **Postage:** 379 mined transactions per profile, no differences: 233 returns, 131 reverts with no data and 15 with `Panic(0x11)`. No logs, and slots 0 to 7 stayed empty. They cover calldata of 0 to 5 bytes and one byte short, unknown selectors, sent value, extra calldata, dirty high bits in every narrow argument, each threshold with its neighbours, and the edges of `uint256`, `int128` and `int16`. The build with `>=` differs in 2 of the 379.
- **GuildToken:** five deployments and random histories, 335 transactions per profile, no differences in results, logs, balances, allowances or supply. Two of the deployments revert as they should. The build that debits the spender differs.

The minimal contracts for limits 1 to 5 and for the table index were run as well, in both profiles. **All behave as the language definition says. These are limits of the prover and not faults of the compiler.** Samples show that only for the inputs that were run.

## Limits of the prover

Each contract and specification below is complete. Before each `SPEC`'s `call`, put `specification A` and `create() {}`. Every limit fails safely: nothing is claimed. All but limit 5 fail in both profiles, or, for limit 6, only in the default one.

### 1. A `bytesN` argument shorter than `bytes32` never proves

```text
contract A { fn f(x: bytes4) external pure -> bytes4 { return x; } }
call f(x: bytes4) -> (bytes4) { return x }
```

```text
MISMATCH PROOF_DIFFERS: f: the code returns where the specification reverts
  when 2^32*arg0 - 2^256 >= 0
  when (2^32*arg0)%2^256 = 0
  when (arg0)%2^224 != 0
```

No value meets these conditions: the second contradicts the third. The guide lists all elementary ABI types as supported. A `bytes32` argument proves.

### 2. A checked product fails when its left side is a sum or a product and its right side is a literal

```text
contract A { fn f(x: uint8) external pure -> uint256 { return (uint256(x) + 7) * 3; } }
call f(x: uint8) -> (uint256) { return 3 * x + 21 }
```

```text
MISMATCH PROOF_DIFFERS: f: the code reverts where the specification returns
  when -arg0 + 255 >= 0
  when (3*arg0 + 21)/arg0 + 7 - 3 != 0
```

The overflow check divides the product by its left side, and the prover does not see that `3 * a / a` is 3 unless `a` is a single value. `uint256(x) * 120 * 3` fails too. `3 * (uint256(x) * 120)` proves, so writing the literal first avoids this. The printed condition also lacks parentheses: it means `(3*arg0 + 21) / (arg0 + 7) - 3`.

### 3. Checked `+` and `-` on `int256` do not prove

```text
contract A { fn f(a: int256, b: int256) external pure -> int256 { return a + b; } }
call f(a: int256, b: int256) -> (int256) {
  let s = signed(a) + signed(b)
  panic 0x11 unless s >= -(2 ** 255) && s < 2 ** 255
  return low(256, s)
}
```

```text
MISMATCH PROOF_DIFFERS: f: the code returns where the specification reverts
  when -arg0 + -arg1 + (2^256-1) >= 0
  when -((arg0 ^ arg0 + arg1) & (arg0 + arg1 ^ arg1)) + (2^255-1) >= 0
  when -arg0 + (2^255-1) >= 0
  when -arg1 + (2^255-1) >= 0
  when arg0 + arg1 - 2^255 >= 0
```

No value meets these conditions either. `int248` and narrower types prove.

### 4. Joining bits with `|` does not prove, even against `bor`

```text
contract A { fn f(hi: uint8, lo: uint8) external pure -> uint16 { return uint16(hi) << 8 | uint16(lo); } }
call f(hi: uint8, lo: uint8) -> (uint16) { return bor(256 * hi, lo) }
```

```text
MISMATCH PROOF_DIFFERS: f: the returned data
  when -arg1 + 255 >= 0
  when -arg0 + 255 >= 0
```

`return 256 * hi + lo` fails the same way. `&` and `^` on two `uint8` arguments prove against `band` and `bxor`.

### 5. The same event emitted in two places fails in the optimized profile

```text
contract A {
    storage n: uint256;
    event Changed(who: address indexed, value: uint256);
    constructor() {}
    fn f(x: uint256) external { n = x; emit Changed(caller, x); }
    fn g(x: uint256) external { n = x; emit Changed(caller, x + 1); }
}
field n: uint256
event Changed(address indexed, uint256)
call f(x: uint256) { n := x  emit Changed(caller, x) }
call g(x: uint256) {
  panic 0x11 unless x + 1 < 2 ** 256
  n := x
  emit Changed(caller, x + 1)
}
```

```text
MISMATCH PROOF_UNSUPPORTED: f: a load of unknown memory at byte 108
MISMATCH PROOF_UNSUPPORTED: g: a load of unknown memory at byte 55
```

The default profile proves, and so does the optimized one with only `f`. When a 32-byte constant such as an event's topic is used more than once, `solc` stores it once after the code and loads it with `CODECOPY`. Two `emit` of one event in a constructor put that constant after the runtime, and the build is then refused with `CREATION_MISMATCH: the creation code does not end with the runtime`. That message suggests a damaged build, and the build is sound.

**This matters most.** Any ordinary ERC-20 token emits `Transfer` in more than one place.

### 6. A loop past about 60 steps stalls in the default profile

```text
contract A { fn f(n: uint8) external pure -> uint256 {
  require(n <= 80); let mut s: uint256 = 0; while s < n { s += 1; } return s; } }
call f(n: uint8) -> (uint256) { require n <= 80  return n }
```

| Bound | 48 | 64 | 80 | 96 | 128 | 254 |
| --- | --- | --- | --- | --- | --- | --- |
| Default | 0.2 s | 1.2 s | 11.6 s | 24.1 s | none in 25 s | none in 25 s |
| Optimized | 0.2 s | 0.1 s | 0.2 s | 0.2 s | 0.4 s | 0.8 s |

A loop bounded only by its `uint8` counter took 789 s in the default profile and then proved. **The loop without a bound, `for i in 0..n` with `n: uint256`, gave no answer in 25 minutes and was stopped.** The optimized build of the same source prints `PROOF_EXHAUSTED` in 4 s. `verification/spec.sh` has no time limit of its own, so in the default profile an author sees a command that hangs. The [RFC](rfcs/0033-proof.md#close-proof) asks for exhausted resources to fail with a distinct reason, and here they do not.

### 7. An index the code computes is not supported

```text
contract A { fn f(i: uint256) external pure -> uint256 { let t: [uint256; 4] = [5, 7, 11, 13]; return t[i]; } }
call f(i: uint256) -> (uint256) { panic 0x32 unless i < 4 return pick(i, 5, 7, 11, 13) }
```

```text
MISMATCH PROOF_UNSUPPORTED: f: an instruction on a word that is not constant at byte 104
  when -arg0 + 3 >= 0
```

Postage indexes a table too and proves, because its index is a known number on each path. The guide lists `pick` but does not list this limit.

## The guide

**Wrong or missing**

1. It says a proof covers "any storage" but not what follows from that. A field narrower than a word can hold a value its type does not allow, the contract then reverts with no data, and the specification must say so. The rule is in [the language definition](language.md#contracts), and declaring `field frozen: bool` does not imply it. Every contract with a `bool`, `address` or `uint128` field meets this. The guide needs an example, or the prover could add the rule from the field's type.
2. "What is supported" does not list limits 1 to 7. Limits 1 and 5 contradict it: it names the ABI's elementary types, and events in the optimized profile.
3. It does not say how a `bytesN` or `bool` value reads. A `bytes4` is the left end of its word, so `0x42554c4b` must be written `0x42554c4b * 2 ** 224`.
4. It does not say that storage is zero when `create` starts. The specification of a constructor that adds to a balance depends on it.

**Unclear**

5. `PROOF_DIFFERS` covers both "different" and "not shown equal". The guide says to try values that satisfy the conditions. In limits 1 to 3 no such value exists, and an author can lose much time looking. If the message said which of the two it is, or gave a value, that would help more than anything else here.
6. Which words are reserved. `band` was refused as "a keyword", and it is in the table of functions.
7. An entry that proves is not listed when another fails, and each entry reports only its first failure. The conditions start with one line for each selector tested before this one, which is noise.
8. A specification cannot name a shared calculation. `quote` and `insure` repeat the same twelve lines, and a reviewer must compare them by eye.
9. `opcode 90` should be a name, and the message should say "external call".
10. `SPEC_INVALID: mint: a value that is not a word` does not say which value or line.

**Good**

The refusals for a missing entry, a missing field, a wrong field type, a reused name and a misspelled statement were immediate and exact. Conditions that name `arg0` and `storage[keccak(caller, 4)]` can be read without help. The search answers in about a second, so writing a specification is interactive. The full check takes about a minute.

[The language definition](language.md) does not show how to name an enum's variant. `Class.Letter` was a guess, and it is right.

## Follow-up after this log

Another agent changed the prover after this log was written. The model of the EVM, the meaning of a specification and the final theorem did not change. The kernel checks each new rule.

| Limit | Now |
| --- | --- |
| 1. Short `bytesN` | Proves. A factor shared with the modulus is moved out of a remainder |
| 2. Checked products | Prove with the literal on either side |
| 3. `int256` `+` and `-` | Prove. A new rule gives the sign bit of `&`, `\|` and `^` |
| 4. `\|` | Proves against `bor` and against a sum |
| 5. One event from several places | Proves in both profiles, also in a constructor. The words after the code are known constants, and the runtime may stand anywhere in the creation code |
| 6. Long loops | A bound of 254 proves, with its kernel check, in 22 s by default and 10 s optimized. The unbounded loop stops with `PROOF_EXHAUSTED` in 6 s and 1 s |
| 7. A computed index | Still `PROOF_UNSUPPORTED` |

`PROOF_DIFFERS` now says whether the ends differ, with a transaction that shows it, or could not be shown equal. An external call is named, and the entry points that prove are listed. The guide has the missing rules from points 1 to 4 above, and says which names are reserved (point 6).

**The contracts.** GuildToken emits the ERC-20 `Transfer` from the constructor, `mint`, `burn` and twice from `move`. Postage takes a `bytes2` prefix, writes `rate * kilos * 3 / 4` and `price * 2`, and `label` joins the prefix and the class with `|`. Both prove in both profiles. The Anvil runs above were of the earlier contracts and were not repeated.
