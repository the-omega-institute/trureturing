import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumBounds.AnisotropicCHSHRotation
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations for the projective event and the three orientation certificates. -/

namespace Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation

open _root_.D5.S3.QuantumBounds.AnisotropicCHSHRotation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (sensitivity)
open Real Set MeasureTheory

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

local instance : Fact (0 < π) := ⟨pi_pos⟩

private abbrev rotationSignature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Plane, Plane)
    (fun _ => ℝ) (fun _ => Set ProjectiveAngle)

private abbrev rotationArena : Arena where
  signature := rotationSignature
  Law r := ∀ {p q : Plane} (β : ℝ), lengthSq p ≤ 1 → lengthSq q ≤ 1 →
    let event := r.readout () ⟨p, q⟩ β
    event = arc p q β ∪ arc q p β ∧
    Disjoint (arc p q β) (arc q p β) ∧
    ((arc p q β).Nonempty ↔ 1 < amplitudeSq p q β) ∧
    ((arc q p β).Nonempty ↔ 1 < amplitudeSq q p β) ∧
    (volume event).toReal / π =
      2 / π * (halfWidth (amplitudeSq p q β) + halfWidth (amplitudeSq q p β)) ∧
    (∀ θ : ℝ, (θ : ProjectiveAngle) ∈ event ↔ 2 < maxScore p q β θ)

private def rotationActual : Realization rotationSignature :=
  realize rotationSignature (fun _ pq β => violationSet pq.1 pq.2 β) (fun e => nomatch e)

private def rotationRejected : Realization rotationSignature :=
  realize rotationSignature (fun _ _ _ => univ) (fun e => nomatch e)

private theorem rotation_rejected : ¬ rotationArena.Law rotationRejected := by
  intro h
  have hzero : lengthSq ((0, 0) : Plane) ≤ 1 := by norm_num [lengthSq]
  have hscore := (h 0 hzero hzero).2.2.2.2.2 0
  have hmem : ((0 : ℝ) : ProjectiveAngle) ∈ rotationRejected.readout () ⟨(0, 0), (0, 0)⟩ 0 :=
    mem_univ _
  have hbad := hscore.mp hmem
  norm_num [maxScore, score, correlator] at hbad

private theorem rotation_dependence : ObservationalDependence rotationSignature rotationActual := by
  intro i
  let p : Plane := (1, 0)
  let q : Plane := (0, 1)
  have hp : lengthSq p ≤ 1 := by norm_num [p, lengthSq]
  have hq : lengthSq q ≤ 1 := by norm_num [q, lengthSq]
  have h0 := (rotation_law 0 hp hq).2.2.2.2.2 0
  have h1 := (rotation_law (π / 3) hp hq).2.2.2.2.2 0
  have hsmall : ¬ 2 < maxScore p q 0 0 := by
    norm_num [p, q, maxScore, score, correlator]
  have hlarge : 2 < maxScore p q (π / 3) 0 := by
    unfold maxScore
    apply lt_max_of_lt_left
    apply lt_max_of_lt_right
    apply lt_of_lt_of_le _ (le_abs_self _)
    have h : 1 < sqrt (3 : ℝ) := (lt_sqrt (by norm_num)).2 (by norm_num)
    norm_num [p, q, score, correlator, cos_pi_div_three, sin_pi_div_three]
    linarith
  refine ⟨⟨p, q⟩, 0, π / 3, ?_⟩
  change violationSet p q 0 ≠ violationSet p q (π / 3)
  intro heq
  exact hsmall (h0.mp (heq ▸ h1.mpr hlarge))

def rotationEvidence : Registration rotationArena (type_of% @rotation_law) where
  actual := rotationActual
  bridge := Iff.rfl
  variation := ⟨@rotation_law, rotationRejected, rotation_rejected⟩
  sensitivity := sensitivity rotationArena.Law rotationActual rotationRejected rotation_rejected
  dependence := rotation_dependence

def rotationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rotation_law) (Realization rotationSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation.rotationUnit
  realizationName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation.rotationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rotationArena⟩
  objectArena := .source ⟨rotationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rotationArena ⟨rotationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rotationSignature
    (fun _ pq β => violationSet pq.1 pq.2 β) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.AnisotropicCHSHRotation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev exampleSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Plane)

private abbrev exampleArena : Arena where
  signature := exampleSignature
  Law r := ∀ (γ : ℝ) (expected : Plane),
    ((γ = -(π / 6) ∧ expected = (19 / 16, 19 / 16)) ∨
     (γ = 0 ∧ expected = (79 / 64, 61 / 64)) ∨
     (γ = π / 3 ∧ expected = (13 / 16, 13 / 16))) →
    let amplitudes := r.readout () () γ
    let p := exampleDirection γ
    let q := exampleDirection (γ + π / 3)
    let β := π / 3
    amplitudes = expected ∧
    violationSet p q β = arc p q β ∪ arc q p β ∧
    Disjoint (arc p q β) (arc q p β) ∧
    ((arc p q β).Nonempty ↔ 1 < expected.1) ∧
    ((arc q p β).Nonempty ↔ 1 < expected.2) ∧
    (volume (violationSet p q β)).toReal / π = 2 / π * (halfWidth expected.1 + halfWidth expected.2)

private def exampleActual : Realization exampleSignature :=
  realize exampleSignature (fun _ _ γ => exampleAmplitudes γ) (fun e => nomatch e)

private def exampleRejected : Realization exampleSignature :=
  realize exampleSignature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private theorem example_rejected : ¬ exampleArena.Law exampleRejected := by
  intro h
  have hr := (h 0 (79 / 64, 61 / 64) (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
  change ((0, 0) : Plane) = (79 / 64, 61 / 64) at hr
  have hfst := congrArg Prod.fst hr
  norm_num at hfst

private theorem example_dependence : ObservationalDependence exampleSignature exampleActual := by
  intro i
  refine ⟨(), 0, π / 3, ?_⟩
  change exampleAmplitudes 0 ≠ exampleAmplitudes (π / 3)
  have h0 := (example_orientations 0 (79 / 64, 61 / 64) (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
  have hx := (example_orientations (π / 3) (13 / 16, 13 / 16) (Or.inr (Or.inr ⟨rfl, rfl⟩))).1
  change exampleAmplitudes 0 = _ at h0
  change exampleAmplitudes (π / 3) = _ at hx
  rw [h0, hx]
  intro heq
  have hfst := congrArg Prod.fst heq
  norm_num at hfst

def exampleEvidence : Registration exampleArena (type_of% @example_orientations) where
  actual := exampleActual
  bridge := Iff.rfl
  variation := ⟨@example_orientations, exampleRejected, example_rejected⟩
  sensitivity := sensitivity exampleArena.Law exampleActual exampleRejected example_rejected
  dependence := example_dependence

def exampleRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@example_orientations) (Realization exampleSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation.exampleUnit
  realizationName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation.exampleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨exampleArena⟩
  objectArena := .source ⟨exampleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exampleArena ⟨exampleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exampleSignature
    (fun _ _ γ => exampleAmplitudes γ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.AnisotropicCHSHRotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation
