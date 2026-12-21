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
            -- RFC 0025: the solc-optimized addition runtimes.
            ``RattleVerify.Proof.counterOpt_correct, ``RattleVerify.Proof.addTwoOpt_correct,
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
            ``RattleVerify.Proof.PoolSwap.swapX_run_calls, ``RattleVerify.Proof.PoolSwap.swapY_run_calls,
            ``RattleVerify.Proof.PoolSwap.swapXForY_calls, ``RattleVerify.Proof.PoolSwap.swapYForX_calls,
            ``RattleVerify.Proof.PoolSwap.swapXForY_callees, ``RattleVerify.Proof.PoolSwap.swapYForX_callees,
            ``RattleVerify.Proof.PoolCorrect.swapXForY_correct, ``RattleVerify.Proof.PoolCorrect.swapYForX_correct,
            ``RattleVerify.Proof.PoolCorrect.swapOk_iff_step,
            ``RattleVerify.Proof.PoolCorrect.swapXForY_refines,
            ``RattleVerify.Proof.PoolCorrect.swapYForX_refines,
            -- RFC 0020: token_alt, multi-contract EVM model, and three-contract swap settlement.
            ``RattleVerify.Proof.TokenAltCorrect.tokenAlt_correct,
            ``RattleVerify.Proof.TokenAltCorrect.tokenAlt_step,
            ``RattleVerify.Proof.TokenAltCorrect.tokenAlt_conservation,
            ``RattleVerify.Evm.runFrom_data_lt,
            ``RattleVerify.Evm.mrunFrom_data_lt,
            ``RattleVerify.Evm.mrunTx_of_runTx,
            ``RattleVerify.Evm.worldEnv_wf,
            ``RattleVerify.Evm.mrunFrom_eq_xrunFrom,
            ``RattleVerify.Evm.runMTx_eq_runXTx,
            ``RattleVerify.Proof.SwapSettlement.token_implements,
            ``RattleVerify.Proof.SwapSettlement.tokenAlt_implements,
            ``RattleVerify.Proof.SwapSettlement.swapXForY_settlement,
            ``RattleVerify.Proof.SwapSettlement.swapYForX_settlement,
            ``RattleVerify.Proof.SwapSettlement.swapXForY_settlement_inv,
            ``RattleVerify.Proof.SwapSettlement.swapYForX_settlement_inv,
            ``RattleVerify.Proof.SwapSettlement.swapXForY_rollback_after_pull,
            ``RattleVerify.Proof.SwapSettlement.swapYForX_rollback_after_pull,
            ``RattleVerify.Proof.SwapSettlement.swapXForY_settlement_token_tokenAlt,
            ``RattleVerify.Proof.SwapSettlement.swapYForX_settlement_token_tokenAlt,
            ``RattleVerify.Proof.SwapSettlement.swapXForY_settlement_tokenAlt_token,
            ``RattleVerify.Proof.SwapSettlement.swapYForX_settlement_tokenAlt_token,
            ``RattleVerify.Proof.SwapSettlement.example_swapX_100_906,
            ``RattleVerify.Proof.SwapSettlement.example_swapX_100_907_revert,
            ``RattleVerify.Proof.SwapSettlement.example_swapX_allow99_revert,
            ``RattleVerify.Proof.SwapSettlement.example_swapY_100_9,
            ``RattleVerify.Proof.SwapSettlement.example_swapX_pow80_997,
            ``RattleVerify.Proof.SwapSettlement.example_swapX_pow80_sub1_996,
            -- RFC 0024 (1/5): Multi deployment helpers and token_alt & pool creation proofs.
            ``RattleVerify.Evm.runMTxs_append,
            ``RattleVerify.Evm.runMTx_eq_runXTx_no_calls,
            ``RattleVerify.Proof.TokenAltCreate.tokenAlt_create,
            ``RattleVerify.Proof.TokenAltCreate.create_R_alt,
            ``RattleVerify.Proof.TokenAltCreate.tokenAlt_lifecycle,
            ``RattleVerify.Proof.PoolCreate.pool_create,
            ``RattleVerify.Proof.PoolCreate.pool_create_zero_x_reverts,
            ``RattleVerify.Proof.PoolCreate.pool_create_zero_y_reverts,
            ``RattleVerify.Proof.PoolCreate.pool_create_dup_reverts,
            ``RattleVerify.Proof.PoolCreate.pool_create_ok,
            ``RattleVerify.Proof.PoolCreate.pool_create_fresh_slots] do
    let axs ← liftCoreM (collectAxioms n)
    IO.println s!"AXIOMS {n} {axs.toList}"
    for a in axs do
      unless allowed.contains a do throwError "FORBIDDEN axiom {a} in {n}"
