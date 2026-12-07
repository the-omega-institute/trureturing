import D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The ordered product readout in the rank-two Toeplitz factorization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo (exists_toeplitz_factorization)
open _root_.D5.S3.Quantum.Matrix.Toeplitz.FactorizationRefutation (IsOrdinaryToeplitz)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

private abbrev productSignature :=
  signature (Σ _ : Mat3, Mat3) (fun _ => Mat3) (fun _ => Mat3)

private def actual : Realization productSignature :=
  realize productSignature (fun _ p R => p.1 * p.2 * R) (fun e => nomatch e)

private def erased : Realization productSignature :=
  realize productSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := productSignature
  Law R := ∀ A : Mat3, A.rank = 2 → ∃ L V H : Mat3,
    IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz V ∧ IsOrdinaryToeplitz H ∧
      A = R.readout () ⟨L, V⟩ H

private theorem erased_fails : ¬ arena.Law erased := by
  classical
  let A : Mat3 := Matrix.diagonal ![1, 1, 0]
  have hRank : A.rank = 2 := by
    change (Matrix.diagonal (![1, 1, 0] : Fin 3 → ℂ)).rank = 2
    rw [Matrix.rank_diagonal]
    have h : ∀ i : Fin 3, (![1, 1, 0] : Fin 3 → ℂ) i ≠ 0 ↔ i.val < 2 := by
      intro i
      fin_cases i <;> norm_num
    let e : {i : Fin 3 // (![1, 1, 0] : Fin 3 → ℂ) i ≠ 0} ≃ Fin 2 :=
      { toFun := fun i => ⟨i.val.val, (h i.val).mp i.property⟩
        invFun := fun i => ⟨⟨i.val, by omega⟩, (h _).mpr i.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  intro law
  obtain ⟨L, V, H, _, _, _, hA⟩ := law A hRank
  change A = 0 at hA
  simp [hA] at hRank

private theorem dependence : ObservationalDependence productSignature actual := by
  intro role
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change (1 : Mat3) * 1 * 0 ≠ 1 * 1 * 1
  simp

def productFamily : Registration arena (type_of% exists_toeplitz_factorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_toeplitz_factorization, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exists_toeplitz_factorization (Realization productSignature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo.exists_toeplitz_factorization.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo.productFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨productFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productSignature (fun _ p R => p.1 * p.2 * R) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo
