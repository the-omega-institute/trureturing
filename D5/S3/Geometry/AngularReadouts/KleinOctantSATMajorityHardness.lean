/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajorityHardness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajorityHardness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Establish the exact raw-word reduction from strict-majority CNF to signed-face positivity on the single-tape model, including its prescribed empty output on malformed source inputs. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorTotal
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityRetagTime

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityHardness
open Complexity StackProgram StackTableauProgram
open KleinOctantSATMajorityDirectory (target)
open KleinOctantSATMajorityWordReduction (language transform)
open KleinOctantSATMajoritySelectorTotal (prepare)
open KleinOctantSATFirstTruePairReadout (positive)
set_option autoImplicit false

private def present : Program 2 (Fin 3) where
  start := 0
  code i := if i=0 then .peek 0 1 2 2 else .halt (decide (i=2))
private def guarded (M : Machine) := select present (TapeToStacks.normalized M) (stop 2 true)
private def code (M : Machine) := (Encoding.fin 2).sum ((TapeToStacks.normalEncoding M).sum Encoding.unit)

private theorem present_run (w : Word) : Exec present present.start (TapeToStacks.regs w [] []) 2
    (!w.isEmpty,TapeToStacks.regs w [] []) := by
  cases w with
  | nil => exact .next (q':=1) rfl (.halt rfl)
  | cons b w => cases b <;> exact .next (q':=2) rfl (.halt rfl)

private theorem preserve_empty {g : Word → Word} (hg : PolyTime g) : PolyTime (fun w => if w.isEmpty then [] else g w) := by
  obtain ⟨M,c,k,good⟩ := hg
  let bound := fun n => 2+18*(n+powerBound c k n+2)
  have hb : PolynomialBound bound := (PolynomialBound.constant 2).add ((PolynomialBound.constant 18).mul
    ((PolynomialBound.identity.add (PolynomialBound.power c k)).add (PolynomialBound.constant 2)))
  let S := compile (guarded M) (code M)
  apply StackCompile.polyTime_of_stack S bound hb
  intro w
  have init : (StackMachine.initial S w).registers=TapeToStacks.regs w [] [] := TapeToStacks.registers_initial w
  change ∃ t r,t≤bound w.length ∧ StackMachine.run S t ⟨S.start,(StackMachine.initial S w).registers⟩=some (true,r) ∧ _
  rw [init]
  cases w with
  | nil =>
    have h := exec_select_no present (TapeToStacks.normalized M) _ (present_run []) (exec_stop 2 true _)
    have compiled := compile_exec (code M) h
    exact ⟨3,_,by dsimp [bound]; omega,compiled,rfl⟩
  | cons b w =>
    obtain ⟨u,tape,hu,run,out⟩ := good (b::w)
    obtain ⟨t,ht,done'⟩ := TapeToStacks.exec_normalized M u (b::w) tape run
    have h := exec_select_yes _ _ (stop 2 true) (present_run (b::w)) done'
    have compiled := compile_exec (code M) h
    simp only [List.length_cons] at hu ht
    exact ⟨2+t,_,by dsimp [bound]; omega,compiled,out⟩

theorem transform_polyTime : PolyTime transform := by
  have post := preserve_empty KleinOctantSATMajorityRetagTime.target_polyTime
  have both := polyTime_comp post KleinOctantSATMajoritySelectorTotal.polyTime
  have same : transform=(fun w => if (prepare w).isEmpty then [] else target (prepare w)) := by
    funext w
    cases h : SAT.decode w with
    | none => simp [transform,prepare,h]
    | some f =>
      have nonempty : (SAT.encode (KleinOctantSATMajoritySelector.formula f)).isEmpty=false := by
        rfl
      simp [transform,prepare,h,nonempty]
  rw [same]
  exact both

theorem strict_majority_to_positive : PolyRed language positive :=
  ⟨transform,transform_polyTime,KleinOctantSATMajorityWordReduction.decision⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityHardness
