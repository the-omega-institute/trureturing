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
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![(3 : ℂ) / 5, 4 / 5; 4 / 5, -(3 / 5)]
  have he : numericalRadius H = 1 ∧ numericalRadius (schurPower H 3) < 1 :=
    ⟨exponent_two_sharp.2.1, exponent_two_sharp.2.2.2⟩
  refine ⟨H, schurPower H 3, ?_⟩
  rw [he.1]
  exact he.2.ne'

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

private abbrev sharpSignature : Signature where
  Params := Unit
  State _ := Matrix (Fin 2) (Fin 2) ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def sharpActual : Realization sharpSignature :=
  realize sharpSignature (fun _ _ A => numericalRadius A) (fun e => nomatch e)

private def sharpConstant : Realization sharpSignature :=
  realize sharpSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev sharpArena : Arena where
  signature := sharpSignature
  Law S :=
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![(3 : ℂ) / 5, 4 / 5; 4 / 5, -(3 / 5)]
    ‖H‖ = 1 ∧ numericalRadius H = 1 ∧ numericalRadius (schurPower H 2) = 1 ∧
      S.readout () () (schurPower H 3) < 1

private theorem sharp_constant_fails : ¬ sharpArena.Law sharpConstant :=
  fun h => (lt_irrefl (1 : ℝ) h.2.2.2)

def sharpEvidence : Registration sharpArena (type_of% @exponent_two_sharp) where
  actual := sharpActual
  bridge := Iff.rfl
  variation := ⟨exponent_two_sharp, sharpConstant, sharp_constant_fails⟩
  sensitivity := ⟨fun i => ⟨sharpConstant, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, sharp_constant_fails⟩, fun e => nomatch e⟩
  dependence := fun _ => by
    obtain ⟨A, B, h⟩ := radius_depends_on_matrix
    exact ⟨(), A, B, h⟩

def sharpRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exponent_two_sharp) (Realization sharpSignature) Unit Unit where
  unitName := `OmegaMath.BhuniaSchurRadius.exponent_two_sharp.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.BhuniaSchurRadius.sharpEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sharpSignature (fun _ _ A => numericalRadius A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.BhuniaSchurRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      stateOperand := some #["arg"]
      functionOperand := false
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.LinearAlgebra.Matrix.BhuniaSchurRadius
