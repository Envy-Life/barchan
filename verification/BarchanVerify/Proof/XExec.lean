import BarchanVerify.Calls
import BarchanVerify.Proof.Exec

/-!
# Stepping a frame that calls out

`XHalts n x f`: with at least `n` fuel from `x`, the frame of `BarchanVerify/Calls.lean` ends as `f`.
It composes like `Exec.Halts`. `XHalts.base` crosses any instruction of the base machine with the
base step fact, so the decode facts and simp sets that step `Evm.step` serve here unchanged.
`XHalts.ext_call`, `extcodesize`, `ext_gas`, `returndatasize` and `returndatacopy` cross the added
instructions. The environment enters only through a hypothesis such as
`env.call c rec = res`: a proof about a runtime that calls a token states what each call returns,
and the theorem holds for every environment that answers so.
-/

namespace BarchanVerify.Proof.XExec

open Evm

variable {code : List UInt8} {dests : List Nat} {call : Call} {env : Env}

def XHalts (code : List UInt8) (dests : List Nat) (call : Call) (env : Env) (n : Nat) (x : XState)
    (f : XFrame) : Prop :=
  ∀ fuel, n ≤ fuel → xrunFrom code dests call env fuel x = f

theorem XHalts.mono {n m : Nat} {x : XState} {f : XFrame} (h : XHalts code dests call env n x f)
    (hnm : n ≤ m) : XHalts code dests call env m x f := fun fuel hf => h fuel (Nat.le_trans hnm hf)

theorem XHalts.cons {n : Nat} {x x' : XState} {f : XFrame} (h : xstep code dests call env x = .inl x')
    (h' : XHalts code dests call env n x' f) : XHalts code dests call env (n + 1) x f := by
  intro fuel hf
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [xrunFrom, h]
  exact h' k (by omega)

theorem XHalts.halt {n : Nat} {x : XState} {h : Halt} {f : XFrame}
    (hs : xstep code dests call env x = .inr h) (hn : 0 < n) (hf : f = x.stop h) :
    XHalts code dests call env n x f := by
  intro fuel hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [xrunFrom, hs, hf]

/-! ## Base instructions -/

/-- Cross an instruction of the base machine. -/
theorem XHalts.base {n : Nat} {s s' : State} {c : List CallRecord} {rd : List UInt8} {f : XFrame}
    (h : step code dests call s = .inl s') (h' : XHalts code dests call env n ⟨s', c, rd⟩ f) :
    XHalts code dests call env (n + 1) ⟨s, c, rd⟩ f :=
  XHalts.cons (xstep_of_step c rd h) h'

/-- Halt on an instruction of the base machine. -/
theorem XHalts.base_halt {n : Nat} {s : State} {c : List CallRecord} {rd : List UInt8} {h : Halt}
    {f : XFrame} (hs : step code dests call s = .inr h) (hx : xop (decode code s.pc) = none) (hn : 0 < n)
    (hf : f = ⟨h, s.storage, s.logs, c⟩) : XHalts code dests call env n ⟨s, c, rd⟩ f :=
  XHalts.halt (xstep_of_halt c rd hs hx) hn hf

/-! ## The added instructions -/

theorem xstep_call {s : State} {c : List CallRecord} {rd : List UInt8} {g to v io is oo os : Word}
    {r : List Word} {res : CallResult} (hd : decode code s.pc = .unsupported 0xf1)
    (hst : s.stack = g :: to :: v :: io :: is :: oo :: os :: r)
    (henv : env.call c (callRecord to v (readMemory s.memory io.toNat is.toNat)) = res) :
    xstep code dests call env ⟨s, c, rd⟩ =
      .inl ⟨{ s with pc := s.pc + 1, stack := (if res.success then 1 else 0) :: r,
                     memory := copyOut s.memory res.data oo.toNat os.toNat,
                     logs := if res.success then s.logs ++ res.logs else s.logs },
            c ++ [callRecord to v (readMemory s.memory io.toNat is.toNat)], res.data⟩ := by
  simp only [xstep, hd, xop, xexec, hst, henv]

/-- Cross a `CALL` whose outcome the environment gives as `res`. The call is appended to the
frame's call list; the buffer holds `res.data`; a success appends the callee's logs. -/
theorem XHalts.ext_call {n : Nat} {s : State} {c : List CallRecord} {rd : List UInt8} {f : XFrame}
    {g to v io is oo os : Word} {r : List Word} {res : CallResult}
    (hd : decode code s.pc = .unsupported 0xf1) (hst : s.stack = g :: to :: v :: io :: is :: oo :: os :: r)
    (henv : env.call c (callRecord to v (readMemory s.memory io.toNat is.toNat)) = res)
    (h' : XHalts code dests call env n
      ⟨{ s with pc := s.pc + 1, stack := (if res.success then 1 else 0) :: r,
                memory := copyOut s.memory res.data oo.toNat os.toNat,
                logs := if res.success then s.logs ++ res.logs else s.logs },
       c ++ [callRecord to v (readMemory s.memory io.toNat is.toNat)], res.data⟩ f) :
    XHalts code dests call env (n + 1) ⟨s, c, rd⟩ f :=
  XHalts.cons (xstep_call hd hst henv) h'

theorem XHalts.extcodesize {n : Nat} {s : State} {c : List CallRecord} {rd : List UInt8} {f : XFrame}
    {a : Word} {r : List Word} {size : Nat} (hd : decode code s.pc = .unsupported 0x3b)
    (hst : s.stack = a :: r) (henv : env.codeSize c (a.setWidth 160) = size)
    (h' : XHalts code dests call env n
      ⟨{ s with pc := s.pc + 1, stack := BitVec.ofNat 256 size :: r }, c, rd⟩ f) :
    XHalts code dests call env (n + 1) ⟨s, c, rd⟩ f :=
  XHalts.cons (by simp only [xstep, hd, xop, xexec, hst, henv, XState.withBase]) h'

theorem XHalts.ext_gas {n : Nat} {s : State} {c : List CallRecord} {rd : List UInt8} {f : XFrame} {w : Word}
    (hd : decode code s.pc = .unsupported 0x5a) (hlen : s.stack.length < 1024)
    (henv : env.gas c s.pc = w)
    (h' : XHalts code dests call env n ⟨{ s with pc := s.pc + 1, stack := w :: s.stack }, c, rd⟩ f) :
    XHalts code dests call env (n + 1) ⟨s, c, rd⟩ f :=
  XHalts.cons (by simp only [xstep, hd, xop, xexec, xexec.xpushed, hlen, henv, if_true,
    XState.withBase]) h'

theorem XHalts.returndatasize {n : Nat} {s : State} {c : List CallRecord} {rd : List UInt8} {f : XFrame}
    (hd : decode code s.pc = .unsupported 0x3d) (hlen : s.stack.length < 1024)
    (h' : XHalts code dests call env n
      ⟨{ s with pc := s.pc + 1, stack := BitVec.ofNat 256 rd.length :: s.stack }, c, rd⟩ f) :
    XHalts code dests call env (n + 1) ⟨s, c, rd⟩ f :=
  XHalts.cons (by simp only [xstep, hd, xop, xexec, xexec.xpushed, hlen, if_true, XState.withBase]) h'

theorem XHalts.returndatacopy {n : Nat} {s : State} {c : List CallRecord} {rd : List UInt8} {f : XFrame}
    {d o len : Word} {r : List Word} (hd : decode code s.pc = .unsupported 0x3e)
    (hst : s.stack = d :: o :: len :: r) (hb : o.toNat + len.toNat ≤ rd.length)
    (h' : XHalts code dests call env n
      ⟨{ s with pc := s.pc + 1, stack := r, memory := copyIn s.memory rd d.toNat o.toNat len.toNat }, c, rd⟩
      f) :
    XHalts code dests call env (n + 1) ⟨s, c, rd⟩ f :=
  XHalts.cons (by simp only [xstep, hd, xop, xexec, hst, hb, if_true, XState.withBase]) h'

/-- A whole run from the initial state. -/
theorem xrun_eq {n fuel : Nat} {σ : Storage} {f : XFrame}
    (h : XHalts code (jumpdests code) call env n (XState.init σ) f) (hf : n ≤ fuel) :
    xrun fuel code call env σ = f := h fuel hf

end BarchanVerify.Proof.XExec
