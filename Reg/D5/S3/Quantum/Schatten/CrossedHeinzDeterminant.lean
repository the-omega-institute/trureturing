import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Mat3) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ M => ‖M.det‖) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {t : ℝ} (_ : 0 < t) (_ : 0 < 1-t) (_ : t ≠ 1/2),
    ∃ A B : Mat3, A.PosSemidef ∧ B.PosSemidef ∧
      ‖(A+B).det‖ < R.readout () () (crossedHeinz t A B)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, B, _, _, hgap⟩ := @h (1/4) (by norm_num) (by norm_num) (by norm_num)
  exact (not_lt_of_ge (norm_nonneg ((A+B).det))) hgap

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : Mat3).det‖ ≠ ‖(1 : Mat3).det‖
  simp

def source_registration :
    Registration arena (type_of% @crossedDeterminantCounterexample) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@crossedDeterminantCounterexample, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@crossedDeterminantCounterexample) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization.crossedDeterminantCounterexample.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => ‖M.det‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev realSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def realActual : Realization realSignature :=
  realize realSignature (fun _ _ x => x) (fun e => nomatch e)

private def realZero : Realization realSignature :=
  realize realSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem realDependence : ObservationalDependence realSignature realActual := by
  intro _
  exact ⟨(), 0, 1, show (0 : ℝ) ≠ 1 from zero_ne_one⟩

namespace Spectral

private abbrev fullArena : Arena where
  signature := realSignature
  Law R := ∀ {n : ℕ} {A : Mat n} (_ : A.PosSemidef)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (a : Fin n → ℝ)
    (_ : A = U.val * diagonal (fun i => (a i : ℂ)) * U.valᴴ) (r : ℝ),
    CFC.rpow A (R.readout () () r) =
      U.val * diagonal (fun i => (↑(a i ^ r) : ℂ)) * U.valᴴ

private theorem rejectedLaw : ¬ fullArena.Law realZero := by
  intro h
  let U : Matrix.unitaryGroup (Fin 1) ℂ := 1
  have hzero : (0 : Mat 1) = U.val * diagonal (fun _ : Fin 1 => (0 : ℂ)) * U.valᴴ := by simp
  have he := @h 1 (0 : Mat 1) Matrix.PosSemidef.zero U (fun _ => 0) hzero 1
  have hz : CFC.rpow (0 : Mat 1) (0 : ℝ) = 1 := CFC.rpow_zero 0 le_rfl
  change CFC.rpow (0 : Mat 1) (0 : ℝ) =
    U.val * diagonal (fun _ : Fin 1 => (↑((0 : ℝ) ^ (1 : ℝ)) : ℂ)) * U.valᴴ at he
  rw [hz] at he
  exact (one_ne_zero : (1 : Mat 1) ≠ 0) (by simpa only [Real.rpow_one, Complex.ofReal_zero,
    Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul] using he)

def family : Registration fullArena (type_of% @rpow_spectral) where
  actual := realActual
  bridge := Iff.rfl
  variation := ⟨@rpow_spectral, realZero, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejectedLaw
  dependence := realDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rpow_spectral) (Realization realSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization.rpow_spectral.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant.Spectral.family
  realizationSource := none
  generated := false
  arena := .source ⟨fullArena⟩
  objectArena := .source ⟨fullArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fullArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realSignature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Spectral

namespace Corner

private abbrev fullArena : Arena where
  signature := realSignature
  Law R := ∀ {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℂ)
    (_ : Uᴴ * U = 1) (M : Mat m) (_ : M.PosSemidef) {r : ℝ} (_ : 0 < r),
    CFC.rpow (U * M * Uᴴ) (R.readout () () r) = U * CFC.rpow M r * Uᴴ

private theorem rejectedLaw : ¬ fullArena.Law realZero := by
  intro h
  have he := @h 1 1 (1 : Mat 1) (by simp) (0 : Mat 1) Matrix.PosSemidef.zero 1 zero_lt_one
  have hz : CFC.rpow (0 : Mat 1) (0 : ℝ) = 1 := CFC.rpow_zero 0 le_rfl
  change CFC.rpow ((1 : Mat 1) * 0 * (1 : Mat 1)ᴴ) (0 : ℝ) =
    1 * CFC.rpow (0 : Mat 1) (1 : ℝ) * (1 : Mat 1)ᴴ at he
  rw [Matrix.mul_zero, Matrix.zero_mul, hz, CFC.zero_rpow one_ne_zero] at he
  exact (one_ne_zero : (1 : Mat 1) ≠ 0) (by simpa using he)

def family : Registration fullArena (type_of% @corner_rpow) where
  actual := realActual
  bridge := Iff.rfl
  variation := ⟨@corner_rpow, realZero, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejectedLaw
  dependence := realDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corner_rpow) (Realization realSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization.corner_rpow.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant.Corner.family
  realizationSource := none
  generated := false
  arena := .source ⟨fullArena⟩
  objectArena := .source ⟨fullArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fullArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realSignature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Corner

namespace Shift

private abbrev fullArena : Arena where
  signature := realSignature
  Law R := ∀ {n : ℕ} (S : Mat n) (_ : 0 ≤ S) {δ : ℝ} (_ : 0 < δ),
    IsStrictlyPositive (S + (R.readout () () δ) • (1 : Mat n))

private theorem rejectedLaw : ¬ fullArena.Law realZero := by
  intro h
  have he := @h 1 (0 : Mat 1) le_rfl 1 zero_lt_one
  change IsStrictlyPositive ((0 : Mat 1) + (0 : ℝ) • (1 : Mat 1)) at he
  have hz : IsStrictlyPositive (0 : Mat 1) := by simpa only [zero_smul, add_zero] using he
  exact not_isUnit_zero hz.isUnit

def family : Registration fullArena (type_of% @shifted_strict) where
  actual := realActual
  bridge := Iff.rfl
  variation := ⟨@shifted_strict, realZero, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejectedLaw
  dependence := realDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shifted_strict) (Realization realSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization.shifted_strict.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant.Shift.family
  realizationSource := none
  generated := false
  arena := .source ⟨fullArena⟩
  objectArena := .source ⟨fullArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fullArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realSignature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Shift

end
end Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
