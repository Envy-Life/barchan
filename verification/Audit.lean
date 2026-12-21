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
            ``RattleVerify.Proof.TokenCreate.create_R, ``RattleVerify.Proof.TokenCreate.token_lifecycle,
            -- RFC 0018: the frame that calls out, the division certificate and the pool specification.
            ``RattleVerify.Evm.xstep_of_step, ``RattleVerify.Evm.xstep_of_halt,
            ``RattleVerify.Evm.xrunFrom_of_runFrom, ``RattleVerify.Proof.XExec.XHalts.ext_call,
            ``RattleVerify.Proof.XExec.XHalts.extcodesize, ``RattleVerify.Proof.XExec.XHalts.returndatacopy,
            ``RattleVerify.Proof.DivMod.divmod_certificate, ``RattleVerify.Proof.DivMod.certificate_unique,
            ``RattleVerify.Proof.DivMod.exec_divmod_certificate, ``RattleVerify.Proof.DivMod.max_div_half,
            ``RattleVerify.Proof.Pool.swap_admitted, ``RattleVerify.Proof.Pool.quote_product,
            ``RattleVerify.Proof.Pool.accounting, ``RattleVerify.Proof.Pool.accounting_fresh,
            ``RattleVerify.Proof.Pool.approve_pool_admitted,
            ``RattleVerify.Proof.Pool.final_burn, ``RattleVerify.Proof.Pool.example_quotes,
            ``RattleVerify.Proof.Pool.example_liquidity,
            -- RFC 0018: the deployed pool runtime's swaps.
            ``RattleVerify.Proof.PoolFns.mul_add_ok, ``RattleVerify.Proof.PoolFns.quote_call,
            ``RattleVerify.Proof.PoolFns.settle_call,
            ``RattleVerify.Proof.PoolSwap.swapX_run, ``RattleVerify.Proof.PoolSwap.swapY_run,
            ``RattleVerify.Proof.PoolCorrect.swapXForY_correct, ``RattleVerify.Proof.PoolCorrect.swapYForX_correct,
            ``RattleVerify.Proof.PoolCorrect.swapOk_iff_step,
            ``RattleVerify.Proof.PoolCorrect.swapXForY_refines,
            ``RattleVerify.Proof.PoolCorrect.swapYForX_refines] do
    let axs ← liftCoreM (collectAxioms n)
    IO.println s!"AXIOMS {n} {axs.toList}"
    for a in axs do
      unless allowed.contains a do throwError "FORBIDDEN axiom {a} in {n}"
