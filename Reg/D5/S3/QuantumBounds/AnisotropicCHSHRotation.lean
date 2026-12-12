import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumBounds.AnisotropicCHSHRotation
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations for the projective event and the two amplitude laws. -/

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

private abbrev diagonalSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Plane)

private abbrev diagonalArena : Arena where
  signature := diagonalSignature
  Law r := ∀ γ : ℝ,
    let amplitudes := r.readout () () γ
    let p := exampleDirection γ
    let q := exampleDirection (γ + π / 3)
    let β := π / 3
    let u := 3 / 4 * lengthSq p + 1 / 4 * lengthSq q + 3 / 8
    let v := 3 / 4 * lengthSq q + 1 / 4 * lengthSq p + 3 / 8
    amplitudes = (u, v) ∧
    violationSet p q β = arc p q β ∪ arc q p β ∧
    Disjoint (arc p q β) (arc q p β) ∧
    ((arc p q β).Nonempty ↔ 1 < u) ∧
    ((arc q p β).Nonempty ↔ 1 < v) ∧
    (volume (violationSet p q β)).toReal / π = 2 / π * (halfWidth u + halfWidth v) ∧
    (∀ θ : ℝ, (θ : ProjectiveAngle) ∈ violationSet p q β ↔ 2 < maxScore p q β θ)

private def diagonalActual : Realization diagonalSignature :=
  realize diagonalSignature (fun _ _ γ => exampleAmplitudes γ) (fun e => nomatch e)

private def diagonalRejected : Realization diagonalSignature :=
  realize diagonalSignature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private theorem diagonal_length_pi_third : lengthSq (exampleDirection (π / 3)) = 7 / 16 := by
  simp only [exampleDirection, transformedDirection, one_mul, zero_mul, zero_add,
    add_zero, lengthSq, cos_pi_div_three, mul_pow, sq_sin_pi_div_three]
  norm_num

private theorem diagonal_zero : (exampleAmplitudes 0).1 = 79 / 64 := by
  have hp : lengthSq (exampleDirection 0) = 1 := by
    norm_num [exampleDirection, transformedDirection, lengthSq]
  have h := congrArg Prod.fst (diagonal_pi_div_three 0).1
  norm_num [Prod.fst, hp, diagonal_length_pi_third] at h
  exact h

private theorem diagonal_pi_third : (exampleAmplitudes (π / 3)).1 = 13 / 16 := by
  have hq : lengthSq (exampleDirection (π / 3 + π / 3)) = 7 / 16 := by
    rw [show π / 3 + π / 3 = π - π / 3 by ring]
    simpa [exampleDirection, transformedDirection, lengthSq, cos_pi_sub, sin_pi_sub]
      using diagonal_length_pi_third
  have h := congrArg Prod.fst (diagonal_pi_div_three (π / 3)).1
  norm_num [Prod.fst, diagonal_length_pi_third, hq] at h
  exact h

private theorem diagonal_rejected : ¬ diagonalArena.Law diagonalRejected := by
  intro h
  have hzero := congrArg Prod.fst ((h 0).1.trans (diagonal_pi_div_three 0).1.symm)
  change (0 : ℝ) = (exampleAmplitudes 0).1 at hzero
  rw [diagonal_zero] at hzero
  norm_num at hzero

private theorem diagonal_dependence : ObservationalDependence diagonalSignature diagonalActual := by
  intro i
  refine ⟨(), 0, π / 3, ?_⟩
  intro heq
  change exampleAmplitudes 0 = exampleAmplitudes (π / 3) at heq
  have h := congrArg Prod.fst heq
  rw [diagonal_zero, diagonal_pi_third] at h
  norm_num at h

def diagonalEvidence : Registration diagonalArena (type_of% @diagonal_pi_div_three) where
  actual := diagonalActual
  bridge := Iff.rfl
  variation := ⟨@diagonal_pi_div_three, diagonalRejected, diagonal_rejected⟩
  sensitivity := sensitivity diagonalArena.Law diagonalActual diagonalRejected diagonal_rejected
  dependence := diagonal_dependence

def diagonalRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@diagonal_pi_div_three) (Realization diagonalSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation.diagonalUnit
  realizationName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation.diagonalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨diagonalArena⟩
  objectArena := .source ⟨diagonalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source diagonalArena ⟨diagonalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize diagonalSignature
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
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev orthogonalSignature : Signature where
  Params := ℝ
  State _ := Plane × Plane
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- The two roles read the ordered amplitude pair at a fixed orientation and varying tensor. -/
private def orthogonalReadout (role : Bool) (γ : ℝ) (tensor : Plane × Plane) : ℝ :=
  let p := transformedDirection tensor.1 tensor.2 γ
  let q := transformedDirection tensor.1 tensor.2 (γ + π / 2)
  match role with
  | true => amplitudeSq p q (π / 2)
  | false => amplitudeSq q p (π / 2)

private abbrev orthogonalArena : Arena where
  signature := orthogonalSignature
  Law r := ∀ (γ : ℝ) (tensor : Plane × Plane),
    let _p := transformedDirection tensor.1 tensor.2 γ
    let _q := transformedDirection tensor.1 tensor.2 (γ + π / 2)
    let u := r.readout true γ tensor
    let v := r.readout false γ tensor
    let frobeniusSq := lengthSq tensor.1 + lengthSq tensor.2
    let absDet := |tensor.1.1 * tensor.2.2 - tensor.1.2 * tensor.2.1|
    u = frobeniusSq / 2 + absDet ∧ v = frobeniusSq / 2 + absDet ∧
    (∀ s₁ s₂ : ℝ, frobeniusSq = s₁ ^ 2 + s₂ ^ 2 → absDet = s₁ * s₂ →
      u = (s₁ + s₂) ^ 2 / 2 ∧ v = (s₁ + s₂) ^ 2 / 2)

private def orthogonalActual : Realization orthogonalSignature :=
  realize orthogonalSignature orthogonalReadout (fun e => nomatch e)

private def orthogonalRejected (role : Bool) : Realization orthogonalSignature :=
  realize orthogonalSignature
    (fun i γ tensor => if i = role then 0 else orthogonalReadout i γ tensor)
    (fun e => nomatch e)

private def zeroTensor : Plane × Plane := ((0, 0), (0, 0))

private def identityTensor : Plane × Plane := ((1, 0), (0, 1))

private theorem orthogonal_rejected (role : Bool) :
    ¬ orthogonalArena.Law (orthogonalRejected role) := by
  intro h
  have hI := h 0 identityTensor
  cases role
  · have hbad := hI.2.1
    norm_num [orthogonalRejected, realize, identityTensor, lengthSq] at hbad
  · have hbad := hI.1
    norm_num [orthogonalRejected, realize, identityTensor, lengthSq] at hbad

private theorem orthogonal_dependence :
    ObservationalDependence orthogonalSignature orthogonalActual := by
  intro role
  refine ⟨0, zeroTensor, identityTensor, ?_⟩
  intro heq
  change orthogonalReadout role 0 zeroTensor = orthogonalReadout role 0 identityTensor at heq
  have hz := orthogonal_openings 0 zeroTensor
  have hI := orthogonal_openings 0 identityTensor
  cases role
  · simp only [orthogonalReadout] at heq
    rw [hz.2.1, hI.2.1] at heq
    norm_num [zeroTensor, identityTensor, lengthSq] at heq
  · simp only [orthogonalReadout] at heq
    rw [hz.1, hI.1] at heq
    norm_num [zeroTensor, identityTensor, lengthSq] at heq

def orthogonalEvidence : Registration orthogonalArena (type_of% @orthogonal_openings) where
  actual := orthogonalActual
  bridge := Iff.rfl
  variation := ⟨@orthogonal_openings, orthogonalRejected false, orthogonal_rejected false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨orthogonalRejected role, ?_, rfl, orthogonal_rejected role⟩
      intro i hi
      funext γ tensor
      simp [orthogonalActual, orthogonalRejected, realize, hi]
    · intro e
      exact nomatch e
  dependence := orthogonal_dependence

def orthogonalRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@orthogonal_openings) (Realization orthogonalSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation.orthogonalUnit
  realizationName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation.orthogonalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨orthogonalArena⟩
  objectArena := .source ⟨orthogonalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orthogonalArena ⟨orthogonalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orthogonalSignature orthogonalReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.AnisotropicCHSHRotation
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "value"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "value"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.QuantumBounds.AnisotropicCHSHRotation
