import D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
import D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the number of unimodular vectors and the index of the corner group. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups
open _root_.D5.S3.Factorization.JordanCototientRecordLimitInfinity (J)

private theorem index_two : (cornerGroup 2).index = 1 := by
  have h : cornerGroup 2 = ⊤ := by
    rw [eq_top_iff]
    exact fun g _ => (congruenceSubgroup_le_cornerGroup_iff 2 1).2 (Or.inl le_rfl)
      (fun i j => one_dvd _)
  rw [h, Subgroup.index_top]

private theorem index_three : (cornerGroup 3).index ≠ 1 := by
  intro h
  have h1 := (congruenceSubgroup_le_cornerGroup_iff 3 1).1
    (by rw [Subgroup.index_eq_one.1 h]; exact le_top)
  revert h1
  decide

namespace JordanCount

private abbrev sig : Signature :=
  signature (ℕ)
    (fun _ => ℕ)
    (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ p x =>
    J p x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ (n : ℕ) {m : ℕ} (_ : m ≠ 0),
      (Nat.card {v : Fin n → ZMod m // ∃ w : Fin n → ZMod m, w ⬝ᵥ v = 1} : ℝ) = ρ.readout () n m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (card_unimodular_eq_jordanTotient 0 one_ne_zero).symm.trans (h 0 one_ne_zero)
  change J ((0 : ℕ) : ℝ) 1 = 0 at h1
  simp [J] at h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨0, 1, 2, ?_⟩
  change J ((0 : ℕ) : ℝ) 1 ≠ J ((0 : ℕ) : ℝ) 2
  simp [J, Nat.prime_two.primeFactors]

def source : Registration arena (type_of% @card_unimodular_eq_jordanTotient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_unimodular_eq_jordanTotient, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_unimodular_eq_jordanTotient) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex.card_unimodular_eq_jordanTotient.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex.JordanCount.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    J p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end JordanCount

namespace Index

private abbrev sig : Signature :=
  signature (Unit)
    (fun _ => ℕ)
    (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    ((cornerGroup x).index : ℝ)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n r m : ℕ} (_ : Odd m) (_ : n - 1 = 2 ^ r * m),
      (n + 1).factorial ∣ Nat.card SL(n, ZMod 2) ∧
        ρ.readout () () n =
          (Nat.card SL(n, ZMod 2) / (n + 1).factorial : ℕ) * 2 ^ (r * n) * J n m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (h (n := 2) (r := 0) (m := 1) odd_one rfl).2
  rw [← (index_cornerGroup (n := 2) (r := 0) (m := 1) odd_one rfl).2, index_two] at h1
  change (0 : ℝ) = ((1 : ℕ) : ℝ) at h1
  simp at h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 2, 3, ?_⟩
  change ((cornerGroup 2).index : ℝ) ≠ ((cornerGroup 3).index : ℝ)
  rw [index_two]
  exact fun h => index_three (Nat.cast_injective h).symm

def source : Registration arena (type_of% @index_cornerGroup) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@index_cornerGroup, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@index_cornerGroup) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex.index_cornerGroup.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex.Index.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x =>
    ((cornerGroup x).index : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Index

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerIndex
