import D5.S3.Geometry.ProbabilityTransport.RestrictedSignedProfileExtension
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Reg.Support.SingleDependentReadout

/-! Observe the positive-part budget in the necessary window criterion. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.RestrictedSignedProfileExtension

open _root_.CostTransport.RestrictedSignedProfileExtension
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set

universe u

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ m => m) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law O := ∀ {X : Type u} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (S : Set X) (_ : MeasurableSet S)
    (h : X → ℝ) (_ : Measurable h) {Δ m : ℝ} (_ : 0 ≤ Δ)
    (_ : ∀ᵐ x ∂P.restrict S, |h x| ≤ Δ),
    let p := ∫ x in S, max (h x) 0 ∂P
    let n := ∫ x in S, max (-h x) 0 ∂P
    let feasible := fun g : X → ℝ =>
      Measurable g ∧ g =ᵐ[P.restrict S] h ∧
        (∫ x, g x ∂P) = 0 ∧ (∀ᵐ x ∂P, |g x| ≤ Δ) ∧
        (∫ x, max (g x) 0 ∂P) ≤ m
    ((∃ g, feasible g) ↔ max p n ≤ O.readout () () m ∧ |p - n| ≤ Δ * P.real Sᶜ) ∧
      (max p n ≤ m ∧ |p - n| ≤ Δ * P.real Sᶜ →
        ∃ g c, feasible g ∧ (∀ x ∉ S, g x = c) ∧ (∫ x, max (g x) 0 ∂P) = max p n)

private theorem rejected_law : ¬ (arena.{u}).Law rejected := by
  intro law
  letI : MeasurableSpace (ULift.{u} Unit) := ⊤
  let P : Measure (ULift.{u} Unit) := Measure.dirac (ULift.up ())
  let h : ULift.{u} Unit → ℝ := fun _ => 0
  have hcase := law P univ MeasurableSet.univ h measurable_const (Δ := 0) (m := 0) le_rfl
    (Filter.Eventually.of_forall fun _ => by simp [h])
  have hbad := hcase.1.mp ⟨h, measurable_const, Filter.EventuallyEq.rfl, by simp [h],
    Filter.Eventually.of_forall (fun _ => by simp [h]), by simp [h]⟩
  have hcap := hbad.1
  change max (∫ x in univ, max (h x) 0 ∂P) (∫ x in univ, max (-h x) 0 ∂P) ≤ -1 at hcap
  norm_num [h] at hcap

def sourceRegistration : Registration arena.{u} (type_of% (@extension_characterization.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@extension_characterization.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    (arena.{u}).Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extension_characterization.{u}) (Realization signature) Unit Unit where
  unitName := `CostTransport.RestrictedSignedProfileExtension.extension_characterization.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.RestrictedSignedProfileExtension.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => m) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.RestrictedSignedProfileExtension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.RestrictedSignedProfileExtension
