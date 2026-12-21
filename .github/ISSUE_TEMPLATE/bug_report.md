---
name: Bug report
about: A wrong result, a failed command or a misleading claim. For a security concern, read SECURITY.md first.
labels: bug
---

**Revision:** `git rev-parse HEAD`, and whether `git status` was clean.

**Commands:** every command from a clean checkout, in order.

**Tools:** the output of `target/debug/rattle-evm doctor`, or which tools you skipped.

**Expected:** what should happen, and how you derived it without the compiler (an oracle line, a hand calculation, a Solidity reference).

**Observed:** the full error, or the differing bytes, rows or digests.

**Layer:** which check showed it: translator tests, a Rattle build, the Anvil matrix, a Lean binding, or documentation.
