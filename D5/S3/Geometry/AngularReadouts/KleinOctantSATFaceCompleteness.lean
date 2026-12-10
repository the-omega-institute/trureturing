/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFaceCompleteness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFaceCompleteness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The shared-axis octant face file language is NP-complete under polynomial-time single-tape many-one reductions from raw binary words. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATGraphFileFinish
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisGraphTransducer
import D5.S0.Computability.BinaryMachine.SATHardness
import D5.S0.Computability.BinaryMachine.Reductions

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceCompleteness
open Complexity StackProgram
open KleinOctantSATVariableGraphWriter (checkedWriter checkedEncoding workSlot)
open KleinOctantSATFormulaGraphWords (reduce compileFormula decode_iff word_iff)
open StackMachine (Registers)
set_option autoImplicit false

private def valid := StackFrame.lift workSlot KleinOctantSATGraphFileFinish.writer
private def yes := StackControl.widenLeft (B:=Bool) valid
def writer := StackControl.choose checkedWriter yes (StackControl.widenRight (StackWords.clear (k:=11) 0))
def encoding := StackControl.chooseEncoding checkedEncoding (KleinOctantSATGraphFileFinish.encoding.sum Encoding.bool)

/-- A single finite machine computes the prescribed graph word on every input.
    A malformed SAT file produces the empty word. -/
theorem graph_run (w : Word) :
    ∃ t r, t≤1200*(w.length+1)^2 ∧
      StackMachine.runInput (compile writer encoding) t w=some (true,r) ∧ r 0=reduce w := by
  let orig : Registers 11 := fun j => if j=0 then w else []
  obtain ⟨fuel,mid,ht,raw,post⟩ := KleinOctantSATVariableGraphWriter.checked_run w
  change StackMachine.run (compile checkedWriter checkedEncoding) fuel ⟨checkedEncoding.encode checkedWriter.start,orig⟩=_ at raw
  rw [compile_run] at raw
  obtain ⟨s,hs,pre⟩ := run_exists_exec _ _ _ _ _ raw
  cases h : SAT.decode w with
  | none =>
    rw [h] at pre post
    obtain ⟨lim,untouched⟩ := post
    have clear := StackWords.exec_clear (k:=11) 0 mid
    have all := StackControl.exec_choose checkedWriter yes (StackControl.widenRight (StackWords.clear 0)) pre
      (StackControl.exec_widenRight _ clear)
    have size : (mid (0 : Fin 12)).length=w.length := congrArg List.length untouched
    refine ⟨_,_,?_,compile_exec encoding all,?_⟩
    · change s+((mid (0 : Fin 12)).length+2)≤1200*(w.length+1)^2
      rw [size]; nlinarith
    · simp only [reduce,h,Option.elim_none]
      rfl
  | some f =>
    rw [h] at pre post
    have hw := (decode_iff w f).mp h
    obtain ⟨t,lim,r,body,out⟩ := KleinOctantSATGraphFileFinish.valid_run f
    rw [← hw] at body lim
    obtain ⟨last,full,pull,_⟩ := StackFrame.exec_lift workSlot (by decide +revert) _ body mid post
    have all := StackControl.exec_choose checkedWriter yes (StackControl.widenRight (StackWords.clear 0)) pre
      (StackControl.exec_widenLeft _ full)
    refine ⟨_,_,by nlinarith,compile_exec encoding all,?_⟩
    have val := congrFun pull 0
    change last 0=r 0 at val
    simp only [reduce,h,Option.elim_some]
    exact val.trans out

theorem reduce_polytime : PolyTime reduce := by
  apply StackCompile.polyTime_of_stack (compile writer encoding) (powerBound 1200 2) (PolynomialBound.power 1200 2)
  exact graph_run

theorem sat_to_graph : PolyRed SAT.SAT KleinOctantSATAxisColorReduction.Source :=
  ⟨reduce,reduce_polytime,word_iff⟩

theorem sat_to_faces : PolyRed SAT.SAT KleinOctantSATAxisFaceNP.faces :=
  sat_to_graph.trans KleinOctantSATAxisGraphTransducer.graph_to_faces

/-- The verifier uses one label per shared vertex and checks every input face. -/
theorem faces_np_complete : NPComplete KleinOctantSATAxisFaceNP.faces :=
  NPComplete.of_reduction sat_np_hard sat_to_faces KleinOctantSATAxisFaceNP.inNP

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceCompleteness
