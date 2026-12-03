import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the two-difference formula for excedance matrix entries. -/

namespace Reg.D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

private abbrev EntryRow := (m : ℕ) × (_n : ℕ) × Fin (m + 1)

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature EntryRow
    (fun row => Fin (row.2.1 + 1)) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ row j => differenceEntry row.1 row.2.1 row.2.2 j) (fun e => nomatch e)

private def zeroFamily : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)),
    (excedanceMatrix m n i j : ℚ) = R.readout () ⟨m, n, i⟩ j

private theorem axisNormal : normal ℤ (wordSum ℤ 0 1) = Yp ℤ := by
  have hw : wordsOfCounts 0 1 = {[true]} := by decide
  simp only [wordSum, hw, Finset.sum_singleton, evalWord, mul_one]
  simpa only [pow_zero, pow_one, one_mul] using
    (show normal ℤ (A ℤ false ^ 0 * A ℤ true ^ 1) = Xp ℤ ^ 0 * Yp ℤ ^ 1 by
      simp [-pow_zero, -pow_one, -one_mul])

private theorem axisEntries :
    excedanceMatrix 0 1 0 0 = 0 ∧ excedanceMatrix 0 1 0 1 = 1 := by
  simp only [excedanceMatrix, axisNormal]
  constructor <;> simp [Yp, exponent, MvPolynomial.coeff_X]

private theorem rejectsZero : ¬ arena.Law zeroFamily := by
  intro h
  have hentry : (excedanceMatrix 0 1 0 1 : ℚ) = 0 := h 0 1 0 1
  norm_num [axisEntries.2] at hentry

private theorem dependsOnColumn : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0, 1, 0⟩, 0, 1, ?_⟩
  change differenceEntry 0 1 0 0 ≠ differenceEntry 0 1 0 1
  rw [← matrix_entry, ← matrix_entry, axisEntries.1, axisEntries.2]
  norm_num

def entryEvidence : Registration arena (type_of% @matrix_entry) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨matrix_entry, zeroFamily, rejectsZero⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual zeroFamily rejectsZero
  dependence := dependsOnColumn

def entryRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@matrix_entry) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences.matrix_entry.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences.entryEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨entryEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end

end Reg.D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences
