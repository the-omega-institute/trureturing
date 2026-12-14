import D5.S3.Geometry.UnitQuaternions.OctantRestart.UniformReadout
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the exact maximizing cap over all local Borel events. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.UniformReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.OctantRestart
open LeanInformationAudit Set

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => Set (ℝ × ℝ)) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ n => eventGap n) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable abbrev arena : Arena.{0,0,0,0,0} where
  signature := signature
  Law r := ∀ {n : ℕ} {b : ℝ}, 0 < n → 1 < b → b^3 = (n : ℝ) + 1 →
    MeasurableSet (planarCap (capCut b)) ∧
    planarCap (capCut b) ⊆ planarCap 1 ∧
    r.readout () n (planarCap (capCut b)) = (b-1)*(b+1)^3 / (b^2+b+1)^2 ∧
    IsGreatest {v : ℝ | ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ planarCap 1 ∧
      v = |eventGap n E|} ((b-1)*(b+1)^3 / (b^2+b+1)^2)

private theorem rejectsZero : ¬ arena.Law zeroReadout := by
  intro h
  have bad := (h (n := 7) (b := 2) (by decide) (by norm_num) (by norm_num)).2.2.1
  norm_num [zeroReadout, realize] at bad

private theorem emptyGap : eventGap 7 ∅ = 0 := by simp [eventGap]

noncomputable def source : Registration arena (type_of% @corner_all_events_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@corner_all_events_optimum, zeroReadout, rejectsZero⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout rejectsZero
  dependence := by
    rintro ⟨⟩
    refine ⟨7, ∅, planarCap (3/7), ?_⟩
    change eventGap 7 ∅ ≠ eventGap 7 (planarCap (3/7))
    rw [emptyGap, seven_returns_variation.1]
    norm_num

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corner_all_events_optimum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantRestart.corner_all_events_optimum.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.UniformReadout.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n => eventGap n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantRestart.UniformReadout
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg",
          "fn", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.UniformReadout
