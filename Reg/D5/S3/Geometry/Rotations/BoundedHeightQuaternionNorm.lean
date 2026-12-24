import D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations. The criterion for powers is rebuilt from the observed power `q ^ n`
and the greatest norm from the observed value `(4 M² - 2 M + 1) ^ n`. In both cases the exponent `n`
is the state, and the quaternion `q` or the height bound `M` is the parameter. -/

namespace Reg.D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm

open scoped Quaternion
open Quaternion (normSq)
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes (primitive)
open _root_.D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

/-! ### Primitivity of powers -/

abbrev powSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℍ[ℤ] (fun _ => ℕ) (fun _ => ℍ[ℤ])

def powActual : Realization powSignature :=
  realize powSignature (fun _ q n => q ^ n) (fun e => nomatch e)

private def powOne : Realization powSignature :=
  realize powSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem powDepends : ObservationalDependence powSignature powActual := by
  intro _
  refine ⟨(0 : ℍ[ℤ]), 0, 1, ?_⟩
  change (0 : ℍ[ℤ]) ^ 0 ≠ 0 ^ 1
  simp

abbrev powArena : Arena where
  signature := powSignature
  Law R := ∀ (q : ℍ[ℤ]) (n : ℕ), primitive (R.readout () q n) ↔
    n = 0 ∨ primitive q ∧ (n = 1 ∨ IsCoprime (2 * q.re) (normSq q))

/-- The constant power `1` is primitive, while `0 ^ 1` is not. -/
private theorem powOneFails : ¬ powArena.Law powOne := by
  intro law
  have h : primitive (1 : ℍ[ℤ]) ↔ _ := law 0 1
  have h1 : primitive (1 : ℍ[ℤ]) := fun d hd _ _ _ => isUnit_of_dvd_one (by simpa using hd)
  rcases h.1 h1 with h0 | ⟨h0, -⟩
  · exact one_ne_zero h0
  · exact not_isUnit_zero (h0 0 (by simp) (by simp) (by simp) (by simp))

def powEvidence : Registration powArena (type_of% @primitive_pow_iff) where
  actual := powActual
  bridge := Iff.rfl
  variation := ⟨@primitive_pow_iff, powOne, powOneFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity powArena.Law
    powActual powOne powOneFails
  dependence := powDepends

def powAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @primitive_pow_iff (Realization powSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm.powUnit
  realizationName := `Reg.D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm.powEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨powArena⟩
  objectArena := .source ⟨powArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source powArena ⟨powEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize powSignature (fun _ q n => q ^ n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The greatest reduced norm -/

abbrev normSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℤ (fun _ => ℕ) (fun _ => ℤ)

def normActual : Realization normSignature :=
  realize normSignature (fun _ M n => (4 * M ^ 2 - 2 * M + 1) ^ n) (fun e => nomatch e)

private def normZero : Realization normSignature :=
  realize normSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem normDepends : ObservationalDependence normSignature normActual := by
  intro _
  refine ⟨(2 : ℤ), 0, 1, ?_⟩
  change (4 * (2 : ℤ) ^ 2 - 2 * 2 + 1) ^ 0 ≠ (4 * (2 : ℤ) ^ 2 - 2 * 2 + 1) ^ 1
  norm_num

abbrev normArena : Arena where
  signature := normSignature
  Law R := ∀ {M : ℤ}, 2 ≤ M → ∀ n : ℕ,
    primitive (extremalStep M ^ n) ∧
      normSq (extremalStep M ^ n) = (4 * M ^ 2 - 2 * M + 1) ^ n ∧
      IsGreatest {N : ℤ | ∃ (l : List ℍ[ℤ]) (c : ℤ) (q : ℍ[ℤ]), l.length = n ∧
        (∀ s ∈ l, IsStep M s) ∧ l.prod = c • q ∧ primitive q ∧ normSq q = N}
        (R.readout () M n)

/-- The greatest norm is positive, so the constant value `0` is rejected. -/
private theorem normZeroFails : ¬ normArena.Law normZero := by
  intro law
  have h := (law (M := 2) le_rfl 0).2.2.unique
    (isGreatest_normSq_reduced_product (M := 2) le_rfl 0).2.2
  change (0 : ℤ) = _ at h
  norm_num at h

def normEvidence : Registration normArena (type_of% @isGreatest_normSq_reduced_product) where
  actual := normActual
  bridge := Iff.rfl
  variation := ⟨@isGreatest_normSq_reduced_product, normZero, normZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity normArena.Law
    normActual normZero normZeroFails
  dependence := normDepends

def normAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @isGreatest_normSq_reduced_product (Realization normSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm.normUnit
  realizationName := `Reg.D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm.normEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨normArena⟩
  objectArena := .source ⟨normArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normArena ⟨normEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normSignature (fun _ M n => (4 * M ^ 2 - 2 * M + 1) ^ n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm
