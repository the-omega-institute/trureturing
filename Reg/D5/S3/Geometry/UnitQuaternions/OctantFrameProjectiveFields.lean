import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.RCLike.Basic
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields

/-! The octant coefficient-field laws depend on face-indexed Hamilton transport. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame (Triangle centralLeaf frame)
open _root_.D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields
open _root_.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField (HasProjectiveCoefficients)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit
open scoped Quaternion

abbrev signature := SingleDependentReadout.signature Unit (fun _ => Triangle) (fun _ => ℍ[ℝ])

def actual : Realization signature :=
  realize signature (fun _ _ t => hamiltonBoundary t) (fun e => nomatch e)

def identityTransport : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem identity_has_coefficients (F : IntermediateField ℚ ℝ) :
    HasProjectiveCoefficients F (1 : ℍ[ℝ]) := by
  refine ⟨one_ne_zero, 1, one_ne_zero, ?_⟩
  simpa only [one_smul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one] using
    (show (1 : ℝ) ∈ F ∧ (0 : ℝ) ∈ F ∧
      (0 : ℝ) ∈ F ∧ (0 : ℝ) ∈ F from
      ⟨F.one_mem, F.zero_mem, F.zero_mem, F.zero_mem⟩)

private theorem central_has_rational_coefficients :
    HasProjectiveCoefficients (⊥ : IntermediateField ℚ ℝ)
      (hamiltonBoundary centralLeaf) := by
  apply (projective_field_histogram.1 centralLeaf
    (by decide +kernel)
    ⊥).mp
  let r : ℝ := Real.sqrt ((484 : ℕ) : ℝ)
  change IntermediateField.adjoin ℚ ({r, r, r} : Set ℝ) ≤ ⊥
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  have hroot : r = 22 := by
    change Real.sqrt (484 : ℝ) = 22
    rw [show (484 : ℝ) = 22 * 22 by norm_num, Real.sqrt_mul_self (by norm_num)]
  simp only [hroot, Set.insert_eq_of_mem (Set.mem_singleton _), Set.mem_singleton_iff] at hx
  rw [hx]
  exact (⊥ : IntermediateField ℚ ℝ).natCast_mem 22

private theorem actual_varies : ObservationalDependence signature actual := by
  classical
  have witness : ∃ t ∈ frame, hamiltonBoundary t ≠ hamiltonBoundary centralLeaf := by
    by_contra! same
    apply result
    intro t ht
    rw [same t ht]
    exact central_has_rational_coefficients
  obtain ⟨t, _, differs⟩ := witness
  intro _
  exact ⟨(), t, centralLeaf, differs⟩

namespace Histogram

abbrev arena : Arena where
  signature := signature
  Law r :=
    (∀ t ∈ frame, ∀ F : IntermediateField ℚ ℝ,
      faceField t ≤ F ↔ HasProjectiveCoefficients F (r.readout () () t)) ∧
    frame.length = 64 ∧
    ([1, 2, 4].map fun d =>
      (frame.filter fun t => Module.finrank ℚ (faceField t) == d).length) = [1, 21, 42]

private theorem identity_fails : ¬ arena.Law identityTransport := by
  intro law
  apply result
  intro t ht
  exact (projective_field_histogram.1 t ht ⊥).mp
    ((law.1 t ht ⊥).mpr (identity_has_coefficients ⊥))

def evidence : Registration arena (type_of% (@projective_field_histogram)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨projective_field_histogram, identityTransport, identity_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual identityTransport identity_fails
  dependence := actual_varies

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projective_field_histogram) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields.projective_field_histogram.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields.Histogram.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => hamiltonBoundary t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Histogram

namespace Common

abbrev arena : Arena where
  signature := signature
  Law r :=
    (∀ F : IntermediateField ℚ ℝ, sixPrimeField ≤ F ↔
      ∀ t ∈ frame, HasProjectiveCoefficients F (r.readout () () t)) ∧
    Module.finrank ℚ sixPrimeField = 64

private theorem identity_fails : ¬ arena.Law identityTransport := by
  intro law
  apply result
  exact (common_projective_field.1 ⊥).mp ((law.1 ⊥).mpr
    (fun _ _ => identity_has_coefficients ⊥))

def evidence : Registration arena (type_of% (@common_projective_field)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨common_projective_field, identityTransport, identity_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual identityTransport identity_fails
  dependence := actual_varies

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_projective_field) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields.common_projective_field.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields.Common.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => hamiltonBoundary t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "arg", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Common
end
end Reg.D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields
