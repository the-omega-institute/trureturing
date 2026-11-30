/- GID: D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ProjectiveSimulation/Qubit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact stochastic readout and response of independently mixed qubit PVMs. -/

import D5.S3.Quantum.Measurement.Bloch.QubitBloch
import D5.S3.Quantum.Foundation.FiniteStateChannel
import D5.S3.Weil.ZetaLinear.RankTrace
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Sharp qubit branches, local classical readout and the joint Born probability. -/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker InnerProductSpace
open D5.S3.Quantum.Measurement.FourQubitParentConstruction (B B_formula_core scalarB)
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)

namespace D5.S3.Quantum.Measurement.ProjectiveSimulation

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
abbrev Bloch := EuclideanSpace ℝ (Fin 3)
abbrev QubitPair := Fin 2 × Fin 2

/-- The two outcomes of a sharp qubit measurement along an antipodal axis. -/
def projector (m : Bloch) (b : Bool) : Qubit :=
  (1 / 2 : ℂ) • scalarB 1 (if b then m else -m)

private theorem bloch_neg (m : Bloch) : B (-m) = -B m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B_formula_core] <;> ring

private theorem bloch_hermitian (m : Bloch) : (B m).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [B_formula_core] <;> ring

private theorem bloch_sq (m : Bloch) : B m * B m = (‖m‖ ^ 2 : ℝ) • (1 : Qubit) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [B_formula_core, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- The branch formula gives complementary Hermitian idempotents. -/
theorem projector_pair (m : Bloch) (hm : ‖m‖ = 1) :
    (∀ b, (projector m b).IsHermitian ∧ projector m b * projector m b = projector m b) ∧
      projector m false + projector m true = 1 := by
  have hsq : B m * B m = 1 := by rw [bloch_sq, hm]; simp
  have formTrue : projector m true = (1 / 2 : ℂ) • (1 + B m) := by simp [projector, scalarB]
  have formFalse : projector m false = (1 / 2 : ℂ) • (1 - B m) := by
    simp [projector, scalarB, bloch_neg, sub_eq_add_neg]
  constructor
  · intro b
    cases b
    · rw [formFalse]
      refine ⟨(Matrix.isHermitian_one.sub (bloch_hermitian m)).smul
        (by norm_num : star (1 / 2 : ℂ) = 1 / 2), ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, one_mul,
        one_mul, mul_one, hsq]
      module
    · rw [formTrue]
      refine ⟨(Matrix.isHermitian_one.add (bloch_hermitian m)).smul
        (by norm_num : star (1 / 2 : ℂ) = 1 / 2), ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, one_mul,
        one_mul, mul_one, hsq]
      module
  · rw [formFalse, formTrue]
    module

variable {Ω : Type*} [Fintype Ω]

/-- A finite local mixture of sharp qubit measurements and stochastic outcome maps.
The trivial qubit PVM is represented by using the same output law for both outcomes. -/
def Simulable (A : Ω → Qubit) : Prop :=
  ∃ (r : ℕ) (w : Fin r → ℝ) (m : Fin r → Bloch) (p : Fin r → Bool → Ω → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖m j‖ = 1) ∧
    (∀ j b s, 0 ≤ p j b s) ∧ (∀ j b, ∑ s, p j b s = 1) ∧
    ∀ s, A s = ∑ j, ∑ b, (w j * p j b s : ℝ) • projector (m j) b

/-- Born probability of local effects on the given joint density state. -/
def joint (ρ : DensityState QubitPair) (A C : Qubit) : ℝ :=
  (Matrix.trace (CStarMatrix.ofMatrix.symm ρ.val * (A ⊗ₖ C))).re

/-- Two independently mixed local measurements of one joint density state. -/
def Realizable (P : Ω → Ω → ℝ) : Prop :=
  ∃ (ρ : DensityState QubitPair) (A C : Ω → Qubit),
    Simulable A ∧ Simulable C ∧ ∀ s t, joint ρ (A s) (C t) = P s t

/-- Real linearity of the shared Pauli coordinates. -/
def blochLinear : Bloch →ₗ[ℝ] Qubit where
  toFun := B
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B_formula_core] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_formula_core, Matrix.smul_apply, Complex.real_smul] <;> ring

/-- The real expectation on the existing two-qubit density carrier. -/
def expectation (ρ : DensityState QubitPair) : Matrix QubitPair QubitPair ℂ →ₗ[ℝ] ℝ where
  toFun X := (Matrix.trace (CStarMatrix.ofMatrix.symm ρ.val * X)).re
  map_add' X Y := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

private theorem expectation_one (ρ : DensityState QubitPair) : expectation ρ 1 = 1 := by
  change (Matrix.trace (CStarMatrix.ofMatrix.symm ρ.val * 1)).re = 1
  rw [Matrix.mul_one]
  exact congrArg Complex.re ρ.trace_eq_one

private theorem expectation_square (ρ : DensityState QubitPair)
    {X : Matrix QubitPair QubitPair ℂ} (hX : X.IsHermitian) :
    0 ≤ expectation ρ (X * X) := by
  have hρ : (CStarMatrix.ofMatrix.symm ρ.val).PosSemidef :=
    (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.nonnegative).posSemidef
  have h : (X * X).PosSemidef := by
    simpa only [hX.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  exact RHLinalg.trace_mul_nonneg_of_posSemidef hρ h

/-- A centered Pauli covariance in an arbitrary two-qubit state is contractive. -/
theorem centered_pauli_bound (ρ : DensityState QubitPair) (u w : Bloch) :
    |joint ρ (B u) (B w) - joint ρ (B u) 1 * joint ρ 1 (B w)| ≤ ‖u‖ * ‖w‖ := by
  let U := B u ⊗ₖ (1 : Qubit)
  let W := (1 : Qubit) ⊗ₖ B w
  let E := expectation ρ
  let f := E U
  let g := E W
  let X := U - f • (1 : Matrix QubitPair QubitPair ℂ)
  let Y := W - g • (1 : Matrix QubitPair QubitPair ℂ)
  have hU : U.IsHermitian := by
    change (B u ⊗ₖ (1 : Qubit))ᴴ = _
    simp [U, Matrix.conjTranspose_kronecker, (bloch_hermitian u).eq]
  have hW : W.IsHermitian := by
    change ((1 : Qubit) ⊗ₖ B w)ᴴ = _
    simp [W, Matrix.conjTranspose_kronecker, (bloch_hermitian w).eq]
  have hX : X.IsHermitian := hU.sub (Matrix.isHermitian_one.smul (by rfl : IsSelfAdjoint f))
  have hY : Y.IsHermitian := hW.sub (Matrix.isHermitian_one.smul (by rfl : IsSelfAdjoint g))
  have hUW : U * W = B u ⊗ₖ B w := by
    simp [U, W, ← Matrix.mul_kronecker_mul]
  have hWU : W * U = U * W := by
    rw [hUW]
    simp [W, U, ← Matrix.mul_kronecker_mul]
  have hUU : U * U = (‖u‖ ^ 2 : ℝ) • (1 : Matrix QubitPair QubitPair ℂ) := by
    simp [U, ← Matrix.mul_kronecker_mul, bloch_sq, Matrix.smul_kronecker]
  have hWW : W * W = (‖w‖ ^ 2 : ℝ) • (1 : Matrix QubitPair QubitPair ℂ) := by
    simp [W, ← Matrix.mul_kronecker_mul, bloch_sq, Matrix.kronecker_smul]
  have eOne : E 1 = 1 := expectation_one ρ
  have hxx : E (X * X) = ‖u‖ ^ 2 - f ^ 2 := by
    simp [X, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hUU, eOne, f]
    ring
  have hyy : E (Y * Y) = ‖w‖ ^ 2 - g ^ 2 := by
    simp [Y, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hWW, eOne, g]
    ring
  have hxy : E (X * Y) = E (U * W) - f * g := by
    simp [X, Y, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, eOne, f, g]
  have hyx : E (Y * X) = E (X * Y) := by
    simp [X, Y, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hWU, eOne, f, g]
    ring
  have hab : E (X * Y) ^ 2 ≤ E (X * X) * E (Y * Y) := by
    have h (t : ℝ) :
        0 ≤ E (X * X) * (t*t) + (2 * E (X * Y)) * t + E (Y * Y) := by
      have ht := expectation_square ρ ((hX.smul (by rfl : IsSelfAdjoint t)).add hY)
      change 0 ≤ E ((t • X + Y) * (t • X + Y)) at ht
      simp [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hyx] at ht
      linarith
    have hd := discrim_le_zero h
    unfold discrim at hd
    nlinarith only [hd]
  have hyy0 := expectation_square ρ hY
  change 0 ≤ E (Y * Y) at hyy0
  have hh : (E (X * Y)) ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    calc
      _ ≤ E (X * X) * E (Y * Y) := hab
      _ ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul (by rw [hxx]; nlinarith only [sq_nonneg f])
          (by rw [hyy]; nlinarith only [sq_nonneg g]) hyy0 (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs]
  rw [hxy, hUW] at hh
  exact hh

end D5.S3.Quantum.Measurement.ProjectiveSimulation
