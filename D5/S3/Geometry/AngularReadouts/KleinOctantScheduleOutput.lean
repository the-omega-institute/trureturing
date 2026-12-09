/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantScheduleOutput
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantScheduleOutput
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed finite program writes the whole cursor schedule from two unary dimension counters. The final reversal puts the physical word on register zero and is included in the quartic stack bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantScheduleInit

namespace D5.S3.Geometry.AngularReadouts.KleinOctantScheduleOutput
set_option autoImplicit false
open Complexity StackProgram KleinOctantLinearCounters KleinOctantPermissionWriter KleinOctantScheduleInit
open KleinOctantGridTraversal KleinOctantCursorStack KleinOctantScheduleLoops KleinOctantPrefixStack
open KleinOctantClauseLayout KleinOctantDimensionSchedule

private def optionBit : Encoding (Option Bool) where
  states := 2
  encode | none => 0 | some false => 1 | some true => 2
  decode i := if i=0 then none else some (decide (i=2))
  decode_encode := by decide

private def axisEncoding {L : Type} (e : Encoding L) :=
  (optionBit.sum (e.sum Encoding.bool)).sum (Encoding.fin 3)

private def grid : Code := ⟨_,gridProgram (extra:=6) body.prog,axisEncoding (axisEncoding (axisEncoding body.enc))⟩
private def finish : Code := ⟨_,StackWords.transfer 6 0,Encoding.fin 3⟩
def outputCode := seed.thenDo (prefixCode.thenDo (grid.thenDo finish))

private theorem work_bound (c n : ℕ) : work c n≤2000000*(c+n+2)^2 := by
  let H := c+n+2
  let a := 1466*(110*H)+100*H^2
  let b := 4491*(110*H)+7+(4490*(110*H)+7)
  change 1931*(110*H)+max a b≤2000000*H^2
  have pair : max a b≤a+b := max_le (by omega) (by omega)
  apply (Nat.add_le_add_left pair _).trans
  dsimp only [a,b,H]
  ring_nf
  omega

set_option maxRecDepth 4096 in
/-- On initialized dimensions the physical output word is available in register zero. -/
theorem exec_output (c n : ℕ) :
    ∃ t regs, t≤7000000000*(c+n+2)^4 ∧ Exec outputCode.prog outputCode.prog.start
      (idle c n 0 0 0 0 []) t (true,regs) ∧ regs 0=KleinOctantCursorRouting.schedule c n := by
  let R := c+n*2+1
  let W := width (c+n*2) (n*2+1)
  obtain ⟨t,ht,seeded⟩ := seed_run c n []
  obtain ⟨u,hu,prefixed⟩ := prefix_run c n R 107 W []
  rw [List.append_nil] at prefixed
  obtain ⟨v,hv,filled⟩ := exec_payload c n (literals (filePrefix c n)).reverse
  let word := KleinOctantCursorRouting.schedule c n
  have eq : (script (positions c n)).reverse++(literals (filePrefix c n)).reverse=word.reverse := by
    rw [←List.reverse_append]
    apply congrArg List.reverse
    dsimp only [word]
    rw [←write_eq]
    simp [write,script,literals]
  rw [eq] at filled
  let regs := idle c n R 107 W 0 word.reverse
  have last := StackWords.exec_transfer (k:=12) 6 0 (by decide) regs
  change Exec _ _ _ (2*word.reverse.length+2) (true,StackMachine.set (StackMachine.set regs 6 []) 0 (word.reverse.reverse++[])) at last
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at last
  have done := exec_seq _ _ seeded (exec_seq _ _ prefixed (exec_seq _ _ filled last))
  refine ⟨_,_,?_,done,StackMachine.set_same ..⟩
  have small := work_bound c n
  have count := size_schedule c n
  have loopTime : v≤3000*(c+n+2)^2*(2000000*(c+n+2)^2+10) :=
    hv.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right small _))
  change t+(u+(v+(2*word.length+2)))≤_
  dsimp only [word]
  ring_nf at ht hu count loopTime ⊢
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantScheduleOutput
