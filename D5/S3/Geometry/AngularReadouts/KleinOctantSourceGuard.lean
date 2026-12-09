/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSourceGuard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSourceGuard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two unary headers and the literal-block scan form one uniform single-tape polynomial-time decision procedure on arbitrary binary files. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSourceStack
import D5.S0.Computability.BinaryMachine.StackParse
import D5.S0.Computability.BinaryMachine.StackCompile
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSourceGuard
set_option autoImplicit false

open Complexity KleinOctantSourceStack StackProgram

def guard (xs : List Bool) : Bool := Id.run do
  let some (c,ys) := SAT.readNat xs | return false
  let some (n,tail) := SAT.readNat ys | return false
  return legal c n tail

def program := seq (StackParse.readUnary (k:=3) 0 1) (seq (StackParse.readUnary 0 2) body)

private theorem rowsHeader {xs ys : List Bool} {c : ℕ} (h : SAT.readNat xs=some (c,ys)) :
    Exec (StackParse.readUnary (k:=3) 0 1) (.inl false) (state false xs 0 0 0)
      (2*c+4) (true,state false ys c 0 0) := by
  have e := StackParse.exec_readUnary_encoded (k:=3) 0 1 (by decide) c ys
    (state false xs 0 0 0) (SAT.readNat_eq_some h)
  convert e using 2
  · change _ = 0 + _
    omega
  · funext j
    fin_cases j <;> rfl

private theorem colsHeader {ys tail : List Bool} {n : ℕ} (c : ℕ) (h : SAT.readNat ys=some (n,tail)) :
    Exec (StackParse.readUnary (k:=3) 0 2) (.inl false) (state false ys c 0 0)
      (2*n+4) (true,state false tail c n 0) := by
  have e := StackParse.exec_readUnary_encoded (k:=3) 0 2 (by decide) n tail
    (state false ys c 0 0) (SAT.readNat_eq_some h)
  convert e using 2
  · change _ = 0 + _
    omega
  · funext j
    fin_cases j <;> rfl

private theorem sizes {xs ys : List Bool} {n : ℕ} (h : SAT.readNat xs=some (n,ys)) :
    xs.length=n+1+ys.length := by rw [SAT.readNat_eq_some h]; simp

theorem exec_program (xs : List Bool) :
    ∃ t out, t≤4*(xs.length+1) ∧ Exec program program.start (state false xs 0 0 0) t (guard xs,out) := by
  cases h₁ : SAT.readNat xs with
  | none =>
    have bad := StackParse.exec_readUnary_malformed (k:=3) 0 1 (by decide) xs.length
      (state false xs 0 0 0) (StackParse.readNat_none_eq h₁)
    have e := exec_seq_failure _ (seq (StackParse.readUnary 0 2) body) bad
    refine ⟨2*xs.length+4,StackMachine.set (StackMachine.set (state false xs 0 0 0) 0 []) 1 (List.replicate xs.length true),by omega,?_⟩
    simpa [guard,h₁,program,seq,StackParse.readUnary,StackWords.clear,state,StackMachine.set] using e
  | some p =>
    obtain ⟨c,ys⟩ := p
    have len := sizes h₁
    cases h₂ : SAT.readNat ys with
    | none =>
      have bad := StackParse.exec_readUnary_malformed (k:=3) 0 2 (by decide) ys.length
        (state false ys c 0 0) (StackParse.readNat_none_eq h₂)
      have e := exec_seq _ _ (rowsHeader h₁) (exec_seq_failure _ body bad)
      refine ⟨2*c+4+(2*ys.length+4),StackMachine.set (StackMachine.set (state false ys c 0 0) 0 []) 2 (List.replicate ys.length true),by omega,?_⟩
      simpa [guard,h₁,h₂,program,seq,StackParse.readUnary,StackWords.clear,state,active,StackMachine.set] using e
    | some p =>
      obtain ⟨n,tail⟩ := p
      have len₂ := sizes h₂
      obtain ⟨t,out,lim,h⟩ := exec_body false tail c n
      have e := exec_seq _ _ (rowsHeader h₁) (exec_seq _ _ (colsHeader c h₂) h)
      refine ⟨2*c+4+(2*n+4+t),out,?_,?_⟩
      · omega
      · simpa [guard,h₁,h₂,program,seq,StackParse.readUnary,StackWords.clear,state,active,StackMachine.set] using e

private noncomputable def labels : Encoding Label :=
  let e := (Fintype.equivFin Label).trans (finCongr (show Fintype.card Label=Fintype.card Label-1+1 by
    have := Fintype.card_pos_iff.mpr (⟨Label.eof⟩ : Nonempty Label)
    omega))
  ⟨_,e,e.symm,e.symm_apply_apply⟩

noncomputable def stack := StackProgram.compile program
  (StackParse.readUnaryEncoding.sum (StackParse.readUnaryEncoding.sum labels))

theorem run_stack (xs : List Bool) :
    ∃ t out, t≤4*(xs.length+1) ∧ StackMachine.runInput stack t xs=some (guard xs,out) := by
  obtain ⟨t,out,lim,h⟩ := exec_program xs
  refine ⟨t,out,lim,?_⟩
  have start : (StackMachine.initial stack xs).registers=state false xs 0 0 0 := by
    funext j
    fin_cases j <;> rfl
  unfold StackMachine.runInput
  change StackMachine.run stack t ⟨stack.start,(StackMachine.initial stack xs).registers⟩=_
  rw [start]
  exact compile_exec _ h

/-- The four-stack linear scan incurs at most quadratic time on the single tape. -/
theorem run_tape (xs : List Bool) :
    ∃ t tape, t≤403*(xs.length+1)^2 ∧
      runInput (StackCompile.compile stack) t xs=some (guard xs,tape) := by
  obtain ⟨t,out,lim,h⟩ := run_stack xs
  obtain ⟨s,tape,hs,hr,_⟩ := StackCompile.simulate stack t xs (guard xs,out) h
  refine ⟨s,tape,hs.trans ((StackCompile.budget_mono stack xs.length lim).trans ?_),hr⟩
  change 2*xs.length+2*3+9+4*(xs.length+1)*(4*((3+1)*(xs.length+4*(xs.length+1)+1)+1)+13)≤_
  ring_nf
  omega

theorem in_p : InP (fun xs => guard xs=true) := by
  refine ⟨StackCompile.compile stack,⟨403,2,fun xs => ?_⟩,fun xs => ?_⟩
  · obtain ⟨t,tape,lim,h⟩ := run_tape xs
    exact ⟨t,_,tape,lim,h⟩
  · obtain ⟨t,tape,_,hr⟩ := run_tape xs
    constructor
    · intro yes
      exact ⟨t,tape,by simpa [yes] using hr⟩
    · rintro ⟨time,tape',hr'⟩
      exact congrArg Prod.fst (run_deterministic _ _ hr hr')


end D5.S3.Geometry.AngularReadouts.KleinOctantSourceGuard
