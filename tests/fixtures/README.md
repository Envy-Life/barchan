# Synthetic MIR exports

Except for `real-counter.txt` (a real export, see `tests/translator.rs`), these files are **hand-written** in the adapter's export format (`src/export.rs`, schema `rattle-evm-mir 1`).
They exercise the translator before the Rattle adapter has produced a real export. The compiler hash is a
placeholder and the item ids are computed with Rattle's FNV scheme. They are not real `.rtm` output and do not
satisfy the RFC's "a real `.rtm` fixture drives code generation" criterion.
