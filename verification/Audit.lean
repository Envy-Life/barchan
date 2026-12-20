import Lean
import RattleVerify

/-!
Fails unless every final theorem depends only on Lean's standard axioms. `native_decide` and
`bv_decide` add per-theorem axioms (not only `Lean.ofReduceBool`), and `sorry` adds `sorryAx`, so
this is an allowlist. Prints one `AXIOMS <theorem> <list>` line per theorem for the report.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``RattleVerify.Proof.counter_correct, ``RattleVerify.Proof.addTwo_correct,
            ``RattleVerify.Proof.mir_agrees,
            ``RattleVerify.Proof.storedCounter_correct, ``RattleVerify.Proof.storedAddTwo_correct,
            ``RattleVerify.Proof.callerA_correct, ``RattleVerify.Proof.callerB_correct,
            ``RattleVerify.Proof.create_installs,
            ``RattleVerify.Proof.Ledger.conservation, ``RattleVerify.Proof.Ledger.credit_fits,
            ``RattleVerify.Proof.TokenStorage.commit_R, ``RattleVerify.Proof.TokenStorage.commit_frame,
            ``RattleVerify.Proof.TokenStorage.distinct_of_nodup,
            ``RattleVerify.Proof.Token.spend_ok, ``RattleVerify.Proof.Token.spend_revert,
            ``RattleVerify.Proof.Token.move_ok, ``RattleVerify.Proof.Token.move_revert,
            ``RattleVerify.Proof.TokenCorrect.token_correct, ``RattleVerify.Proof.TokenStep.token_step,
            ``RattleVerify.Proof.TokenStep.token_conservation, ``RattleVerify.Proof.TokenCreate.token_create,
            ``RattleVerify.Proof.TokenCreate.create_R, ``RattleVerify.Proof.TokenCreate.token_lifecycle] do
    let axs ← liftCoreM (collectAxioms n)
    IO.println s!"AXIOMS {n} {axs.toList}"
    for a in axs do
      unless allowed.contains a do throwError "FORBIDDEN axiom {a} in {n}"
