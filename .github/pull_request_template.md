## What changes

<!-- One claim. Say what deliberately does not change. -->

## Evidence

<!-- Each command you ran and its observed result, with counts copied from the output. -->

- [ ] `cargo fmt --all -- --check`, `cargo clippy --locked --all-targets -- -D warnings`, `cargo test --locked`
- [ ] `python3 -I scripts/check-docs.py` and `shellcheck -x scripts/*.sh verification/*.sh`, if docs or scripts changed

## Not run

<!-- Each relevant check you skipped, and why (see docs/verification-claims.md). -->

## Behavior changes

<!-- A reproducer that fails before and passes after. Explain every changed snapshot, expected result or evidence file. -->
