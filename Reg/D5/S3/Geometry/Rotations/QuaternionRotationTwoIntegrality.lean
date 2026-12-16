import D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations. All three public theorems are rebuilt from the observed squared norm
`normSq a b c d`, with the last component `d` as the state and `(a, b, c)` as parameters. -/

namespace Reg.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality

open _root_.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

abbrev normParams := Σ _ : ℤ, Σ _ : ℤ, ℤ

abbrev normSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature normParams (fun _ => ℤ) (fun _ => ℤ)

def normActual : Realization normSignature :=
  realize normSignature (fun _ p d => normSq p.1 p.2.1 p.2.2 d) (fun e => nomatch e)

private def normConst (n : ℤ) : Realization normSignature :=
  realize normSignature (fun _ _ _ => n) (fun e => nomatch e)

private theorem normDepends : ObservationalDependence normSignature normActual := by
  intro _
  refine ⟨⟨0, 0, 0⟩, 0, 1, ?_⟩
  change normSq 0 0 0 0 ≠ normSq 0 0 0 1
  norm_num [normSq]

/-! ### Eight forces even components -/

abbrev evenArena : Arena where
  signature := normSignature
  Law R := ∀ {a b c d : ℤ}, 8 ∣ R.readout () ⟨a, b, c⟩ d → 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d

private theorem evenConstFails : ¬ evenArena.Law (normConst 0) := by
  intro law
  have h := (law (a := 1) (b := 0) (c := 0) (d := 0) (dvd_zero 8)).1
  norm_num at h

def evenEvidence : Registration evenArena (type_of% @two_dvd_of_eight_dvd_normSq) where
  actual := normActual
  bridge := Iff.rfl
  variation := ⟨@two_dvd_of_eight_dvd_normSq, normConst 0, evenConstFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity evenArena.Law
    normActual (normConst 0) evenConstFails
  dependence := normDepends

def evenAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @two_dvd_of_eight_dvd_normSq (Realization normSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality.evenUnit
  realizationName :=
    `Reg.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality.evenEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨evenArena⟩
  objectArena := .source ⟨evenArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source evenArena ⟨evenEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normSignature (fun _ p d => normSq p.1 p.2.1 p.2.2 d)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Integrality at two, row by row -/

abbrev rowArena : Arena where
  signature := normSignature
  Law R := ∀ (a b c d : ℤ) (k : ℕ) (i : Fin 3),
    2 ^ k ∣ R.readout () ⟨a, b, c⟩ d ↔ ∀ j, 2 ^ k ∣ rotNum a b c d i j

private theorem rowConstFails : ¬ rowArena.Law (normConst 1) := by
  intro law
  have h := (law 0 0 0 0 1 0).2 (fun j => by fin_cases j <;> simp [rotNum])
  change (2 : ℤ) ^ 1 ∣ 1 at h
  norm_num at h

def rowEvidence : Registration rowArena (type_of% @two_pow_dvd_normSq_iff_row) where
  actual := normActual
  bridge := Iff.rfl
  variation := ⟨@two_pow_dvd_normSq_iff_row, normConst 1, rowConstFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity rowArena.Law
    normActual (normConst 1) rowConstFails
  dependence := normDepends

def rowAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @two_pow_dvd_normSq_iff_row (Realization normSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality.rowUnit
  realizationName :=
    `Reg.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality.rowEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rowArena⟩
  objectArena := .source ⟨rowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowArena ⟨rowEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normSignature (fun _ p d => normSq p.1 p.2.1 p.2.2 d)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Integrality at two, column by column -/

abbrev colArena : Arena where
  signature := normSignature
  Law R := ∀ (a b c d : ℤ) (k : ℕ) (j : Fin 3),
    2 ^ k ∣ R.readout () ⟨a, b, c⟩ d ↔ ∀ i, 2 ^ k ∣ rotNum a b c d i j

private theorem colConstFails : ¬ colArena.Law (normConst 1) := by
  intro law
  have h := (law 0 0 0 0 1 0).2 (fun i => by fin_cases i <;> simp [rotNum])
  change (2 : ℤ) ^ 1 ∣ 1 at h
  norm_num at h

def colEvidence : Registration colArena (type_of% @two_pow_dvd_normSq_iff_col) where
  actual := normActual
  bridge := Iff.rfl
  variation := ⟨@two_pow_dvd_normSq_iff_col, normConst 1, colConstFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity colArena.Law
    normActual (normConst 1) colConstFails
  dependence := normDepends

def colAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @two_pow_dvd_normSq_iff_col (Realization normSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality.colUnit
  realizationName :=
    `Reg.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality.colEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨colArena⟩
  objectArena := .source ⟨colArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source colArena ⟨colEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normSignature (fun _ p d => normSq p.1 p.2.1 p.2.2 d)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality
