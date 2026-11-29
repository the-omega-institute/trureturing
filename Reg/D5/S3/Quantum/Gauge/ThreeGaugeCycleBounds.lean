import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds

/-! Erasing the forward three-cycle sum admits an infeasible radius. -/

open _root_.D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds

private abbrev sig := Reg.Support.UniverseSingleReadout.signature
  Unit (fun _ => Contrasts) (fun _ => ℝ)

private noncomputable def cycles : Realization sig :=
  realize sig (fun _ _ m => m.forward₁₂ + m.forward₂₃ + m.reverse₃₁) (fun e => nomatch e)

private noncomputable def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (m : Contrasts) (r : ℝ), CanCenter m r ↔
    m.forward₁₂ + m.reverse₂₁ ≤ 2*r ∧ m.forward₁₃ + m.reverse₃₁ ≤ 2*r ∧
    m.forward₂₃ + m.reverse₃₂ ≤ 2*r ∧ R.readout () () m ≤ 3*r ∧
    m.reverse₂₁ + m.reverse₃₂ + m.forward₁₃ ≤ 3*r

private def triangle : Contrasts := ⟨1, 0, 1, 0, 1, 0⟩

private theorem fails : ¬ arena.Law erased := by
  intro h
  have he := h triangle (1/2)
  obtain ⟨x, y, h12, _, _, h31, h23, _⟩ := he.2 (by norm_num [triangle, erased, realize])
  simp only [triangle] at h12 h31 h23
  linarith

private theorem depends : ObservationalDependence sig cycles := by
  intro role
  refine ⟨(), triangle, ⟨0, 0, 0, 0, 0, 0⟩, ?_⟩
  change (1 : ℝ) + 1 + 0 ≠ 0 + 0 + 0
  norm_num

noncomputable def family : Registration arena (type_of% @canCenter_iff_cycleBounds) where
  actual := cycles
  bridge := Iff.rfl
  variation := ⟨@canCenter_iff_cycleBounds, erased, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@canCenter_iff_cycleBounds) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds.unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig cycles.readout cycles.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Gauge.ThreeGaugeCycleBounds
