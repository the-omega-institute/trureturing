import D5.S3.LinearAlgebra.Matrix.BhuniaSchurRadius
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The observed numerical radius of the chosen Schur power connects the all-power law
to the weighted permutation block condition. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open OmegaMath.BhuniaSchurRadius
open scoped Matrix.Norms.L2Operator

namespace Reg.D5.S3.LinearAlgebra.Matrix.BhuniaSchurRadius

noncomputable section

private abbrev signature : Signature where
  Params := ℕ
  State n := Matrix (Fin n) (Fin n) ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ A => numericalRadius A) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law S := ∀ {n : ℕ}, 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (m₀ : ℕ), 3 ≤ m₀ →
    let allPowers := numericalRadius A = ‖A‖ ∧
      ∀ m : ℕ, 0 < m → numericalRadius (schurPower A m) = numericalRadius A ^ m
    let singlePower := S.readout () n (schurPower A m₀) = ‖A‖ ^ m₀
    let block := A = 0 ∨ HasWeightedBlock A ‖A‖
    (allPowers ↔ singlePower) ∧ (singlePower ↔ block)

private theorem identity_block : HasWeightedBlock (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
  let q : Fin 2 ⊕ Fin (2 - 2) ≃ Fin 2 := finSumFinEquiv
  refine ⟨2, by decide, by decide, q, Equiv.refl _, fun _ => 1, 1, fun _ => norm_one, ?_, ?_⟩
  · have h : (1 : Matrix (Fin (2 - 2)) (Fin (2 - 2)) ℂ) = 0 := by
      ext i
      exact Fin.elim0 i
    simp [h]
  · let Q : Matrix (Fin 2) (Fin 2 ⊕ Fin (2 - 2)) ℂ := q.symm.toPEquiv.toMatrix
    change Qᴴ * 1 * Q = _
    have hadj : Qᴴ = (q.toPEquiv.toMatrix : Matrix _ _ ℂ) := by
      ext i j
      simp [Q, Matrix.conjTranspose_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        apply_ite, eq_comm]
      split_ifs with h
      · rw [h, q.symm_apply_apply]
      · exact fun he => h (by rw [he, q.apply_symm_apply])
    rw [hadj, Matrix.mul_one, PEquiv.toMatrix_toPEquiv_mul]
    have hI : Q.submatrix q id = 1 := by
      ext i j
      simp [Q, Matrix.submatrix_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Matrix.one_apply]
    simp [hI, Matrix.fromBlocks_one]

private theorem zero_fails : ¬ arena.Law zeroReadout := by
  intro h
  have hb := (h (by decide : 2 ≤ 2) (1 : Matrix (Fin 2) (Fin 2) ℂ) 3 (by decide)).2.mpr
    (Or.inr (by simpa using identity_block))
  change (0 : ℝ) = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 3 at hb
  simp at hb

private theorem radius_depends_on_matrix :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, numericalRadius A ≠ numericalRadius B := by
  have hzero : numericalRadius (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    have h := result (n := 2) (by decide) 0 3 (by decide)
    simpa using (h.1.mpr (h.2.mpr (Or.inl rfl))).1
  have hone : numericalRadius (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have h := result (n := 2) (by decide) 1 3 (by decide)
    simpa using (h.1.mpr (h.2.mpr (Or.inr (by simpa using identity_block)))).1
  exact ⟨0, 1, by rw [hzero, hone]; exact zero_ne_one⟩

def evidence : Registration arena (type_of% @OmegaMath.BhuniaSchurRadius.result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@OmegaMath.BhuniaSchurRadius.result, zeroReadout, zero_fails⟩
  sensitivity := ⟨fun i => ⟨zeroReadout, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, zero_fails⟩, fun e => nomatch e⟩
  dependence := fun _ => by
    obtain ⟨A, B, h⟩ := radius_depends_on_matrix
    exact ⟨2, A, B, h⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@OmegaMath.BhuniaSchurRadius.result) (Realization signature) Unit Unit where
  unitName := `OmegaMath.BhuniaSchurRadius.result.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.BhuniaSchurRadius.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => numericalRadius A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.BhuniaSchurRadius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value", "fn", "arg"]
      stateBinder := 0
      stateOperand := some #["arg"]
      functionOperand := false
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.LinearAlgebra.Matrix.BhuniaSchurRadius
