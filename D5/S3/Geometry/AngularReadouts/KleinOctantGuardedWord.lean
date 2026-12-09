/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGuardedWord
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGuardedWord
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed transducer retains a dense source file on acceptance of the existing clause guard and clears it on rejection. A private frame holds the guard's destructive scan. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSourceGuard
import D5.S0.Computability.BinaryMachine.StackFrame
import D5.S0.Computability.BinaryMachine.StackControl

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGuardedWord
set_option autoImplicit false
open Complexity StackProgram StackControl
open StackMachine (Registers)
open KleinOctantSourceGuard KleinOctantSourceStack

def keep (xs : Word) := if guard xs then xs else []

private def slot (j : Fin 4) : Fin 6 := if j=0 then 4 else ⟨j.val,by omega⟩
private def test := StackFrame.lift slot KleinOctantSourceGuard.program
private def branch := choose test (widenLeft (stop 5 true)) (widenRight (StackWords.clear 0))
private def program := seq (StackWords.copy (k:=5) 0 4 5) branch

private noncomputable def encoding {L : Type} [Fintype L] (start : L) : Encoding L :=
  let eq := (Fintype.equivFin L).trans (finCongr (show Fintype.card L=Fintype.card L-1+1 by
    have := Fintype.card_pos_iff.mpr (⟨start⟩ : Nonempty L)
    omega))
  ⟨_,eq,eq.symm,eq.symm_apply_apply⟩

noncomputable def machine := StackProgram.compile program
  (StackWords.copyMapEncoding.sum (chooseEncoding (encoding test.start) (Encoding.unit.sum Encoding.bool)))

theorem run_stack (xs : Word) : ∃ t out, t≤10*xs.length+12 ∧
    StackMachine.runInput machine t xs=some (true,out) ∧ out 0=keep xs := by
  let r : Registers 5 := fun j => if j=0 then xs else []
  let saved := StackMachine.set r 4 xs
  have copy := StackWords.exec_copy (k:=5) 0 4 5 (by decide) (by decide) (by decide) r (by rfl)
  have frame : StackFrame.pull slot saved=state false xs 0 0 0 := by funext j; fin_cases j <;> rfl
  obtain ⟨u,small,lim,h⟩ := KleinOctantSourceGuard.exec_program xs
  have inj : Function.Injective slot := by decide +revert
  obtain ⟨mid,run,_,pres⟩ := StackFrame.exec_lift slot inj KleinOctantSourceGuard.program h saved frame
  have original : mid 0=xs := pres 0 (by decide)
  cases b : guard xs with
  | false =>
    rw [b] at run
    have done := StackControl.exec_choose test (widenLeft (stop 5 true)) (widenRight (StackWords.clear 0)) run
      (exec_widenRight _ (StackWords.exec_clear 0 mid))
    have e := exec_seq _ _ copy done
    refine ⟨_,_,?_,compile_exec _ e,?_⟩
    · change 0+5*xs.length+6+(u+((mid 0).length+2))≤_
      rw [original]
      omega
    · rw [show keep xs=[] by simp [keep,b]]
      rfl
  | true =>
    rw [b] at run
    have done := StackControl.exec_choose test (widenLeft (stop 5 true)) (widenRight (StackWords.clear 0)) run
      (exec_widenLeft _ (exec_stop 5 true mid))
    have e := exec_seq _ _ copy done
    exact ⟨_,_,by change 0+5*xs.length+6+(u+1)≤_; omega,compile_exec _ e,by rw [show keep xs=xs by simp [keep,b]]; exact original⟩

theorem polytime : PolyTime keep := by
  apply StackCompile.polyTime_of_stack machine (fun n => 10*n+12) _ run_stack
  exact ⟨12,1,by intro n; simp [powerBound_eq]; omega⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantGuardedWord
