import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.ProbabilityTransport.BoundedDensityDifference
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! The readout varies the lower density bound only in the positive-mass budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.BoundedDensityDifference

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open _root_.CostTransport (exists_bounded_density_difference_iff)

universe u

noncomputable section

@[reducible] def signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ bound => bound) (fun anchor => nomatch anchor)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun anchor => nomatch anchor)

@[reducible] def arena : Arena where
  signature := signature
  Law O := ∀ {X : Type u} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (h : X → ℝ)
    (_ : Measurable h) (_ : Integrable h P) {lo upp : ℝ}
    (_ : lo ≤ 1) (_ : 1 ≤ upp),
    (∃ p q : X → ℝ, Measurable p ∧ Measurable q ∧ Integrable p P ∧ Integrable q P ∧
      (∫ x, p x ∂P) = 1 ∧ (∫ x, q x ∂P) = 1 ∧
      (∀ᵐ x ∂P, (lo ≤ p x ∧ p x ≤ upp) ∧ (lo ≤ q x ∧ q x ≤ upp)) ∧
      (∀ᵐ x ∂P, p x - q x = h x)) ↔
    (∫ x, h x ∂P) = 0 ∧ (∀ᵐ x ∂P, |h x| ≤ upp - lo) ∧
      (∫ x, max (h x) 0 ∂P) ≤ min (1 - O.readout () () lo) (upp - 1)

private theorem rejected_law : ¬ (arena.{u}).Law rejected := by
  intro law
  letI : MeasurableSpace (ULift.{u} Unit) := ⊤
  let P := Measure.dirac (ULift.up ())
  let h : ULift.{u} Unit → ℝ := fun _ => 0
  have law_at_zero := @law _ _ P inferInstance h measurable_const (integrable_const 0)
    0 2 zero_le_one (by norm_num)
  have H := law_at_zero.mp ⟨fun _ => 1, fun _ => 1, measurable_const, measurable_const,
    integrable_const 1, integrable_const 1, by simp, by simp,
    Filter.Eventually.of_forall (fun _ => by norm_num),
    Filter.Eventually.of_forall (fun _ => by simp [h])⟩
  have hbad := H.2.2
  change (∫ x, max (h x) 0 ∂P) ≤ min (1 - (2 : ℝ)) (2 - 1) at hbad
  norm_num [h] at hbad

def sourceRegistration :
    Registration arena.{u} (type_of% (@exists_bounded_density_difference_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_bounded_density_difference_iff.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity (arena.{u}).Law actual
    rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_bounded_density_difference_iff.{u}) (Realization signature) Unit Unit where
  unitName := `CostTransport.exists_bounded_density_difference_iff.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.BoundedDensityDifference.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ bound => bound) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.BoundedDensityDifference
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.BoundedDensityDifference
