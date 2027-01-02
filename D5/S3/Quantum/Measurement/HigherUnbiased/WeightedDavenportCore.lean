/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/WeightedDavenportCore
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/WeightedDavenportCore
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal weighted Davenport characteristic polynomial, quaternion trace and strict spectral certificate. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore

/-- Squared Frobenius norm of a real finite matrix. -/
def sqFrob {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- Explicit three-by-three adjugate. -/
def adj3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![M 1 1*M 2 2-M 1 2*M 2 1, M 0 2*M 2 1-M 0 1*M 2 2, M 0 1*M 1 2-M 0 2*M 1 1;
     M 1 2*M 2 0-M 1 0*M 2 2, M 0 0*M 2 2-M 0 2*M 2 0, M 0 2*M 1 0-M 0 0*M 1 2;
     M 1 0*M 2 1-M 1 1*M 2 0, M 0 1*M 2 0-M 0 0*M 2 1, M 0 0*M 1 1-M 0 1*M 1 0]

theorem adj3_eq_adjugate (M : Matrix (Fin 3) (Fin 3) ℝ) : adj3 M = M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj3, Matrix.adjugate_fin_succ_eq_det_submatrix,
    Matrix.det_fin_two, Matrix.submatrix_apply, Fin.succAbove] <;> ring

/-- Real three-dimensional quaternion rotation numerator. -/
def qRotation (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q 0^2+q 1^2-q 2^2-q 3^2, 2*(q 1*q 2-q 0*q 3), 2*(q 1*q 3+q 0*q 2);
     2*(q 1*q 2+q 0*q 3), q 0^2-q 1^2+q 2^2-q 3^2, 2*(q 2*q 3-q 0*q 1);
     2*(q 1*q 3-q 0*q 2), 2*(q 2*q 3+q 0*q 1), q 0^2-q 1^2-q 2^2+q 3^2]

/-- Literal symmetric Davenport matrix for the quaternion trace functional. -/
def davenport (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![M 0 0+M 1 1+M 2 2, M 1 2-M 2 1, M 2 0-M 0 2, M 0 1-M 1 0;
     M 1 2-M 2 1, M 0 0-M 1 1-M 2 2, M 0 1+M 1 0, M 0 2+M 2 0;
     M 2 0-M 0 2, M 0 1+M 1 0, -M 0 0+M 1 1-M 2 2, M 1 2+M 2 1;
     M 0 1-M 1 0, M 0 2+M 2 0, M 1 2+M 2 1, -M 0 0-M 1 1+M 2 2]

theorem davenport_hermitian (M : Matrix (Fin 3) (Fin 3) ℝ) : (davenport M).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [davenport]

theorem davenport_quadratic (M : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (davenport M *ᵥ q) = Matrix.trace (M * qRotation q) := by
  simp [davenport,qRotation,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

/-- Determinant quartic, with explicit adjugate-square coefficient. -/
theorem davenport_det (M : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - davenport M).det =
      lam^4 - 2*sqFrob M*lam^2 - 8*M.det*lam + (sqFrob M)^2 - 4*sqFrob (adj3 M) := by
  rw [Matrix.det_succ_row_zero]
  simp [sqFrob,adj3,davenport,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,Fin.succAbove]
  ring

/-- A symmetric matrix with no determinant root at or above c has all unit quadratic forms below c. -/
theorem quadratic_lt_of_no_root {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (hH : H.IsHermitian) (c : ℝ)
    (hroot : ∀ lam : ℝ, c ≤ lam → (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - H).det ≠ 0)
    (q : Fin m → ℝ) (hq : q ⬝ᵥ q = 1) : q ⬝ᵥ (H *ᵥ q) < c := by
  let M := c • (1 : Matrix (Fin m) (Fin m) ℝ) - H
  have hM : M.IsHermitian := (Matrix.isHermitian_one.smul (show IsSelfAdjoint c from star_trivial c)).sub hH
  have hpos : M.PosDef := hM.posDef_iff_eigenvalues_pos.mpr (by
    intro i
    by_contra! hi
    let x := (hM.eigenvectorBasis i).ofLp
    have hx : x ≠ 0 := by
      simpa [x] using (hM.eigenvectorBasis.orthonormal.ne_zero i)
    have hev := hM.mulVec_eigenvectorBasis i
    change M *ᵥ x = hM.eigenvalues i • x at hev
    have hzero : ((c-hM.eigenvalues i) • (1 : Matrix (Fin m) (Fin m) ℝ)-H) *ᵥ x=0 := by
      ext j
      have hj := congrFun hev j
      simp [M, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, sub_mul, Finset.sum_sub_distrib] at hj ⊢
      linarith
    exact hroot (c-hM.eigenvalues i) (by linarith) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,hx,hzero⟩))
  have hqn : q ≠ 0 := by
    intro h; subst q; simp at hq
  have hh := hpos.dotProduct_mulVec_pos hqn
  simp only [star_trivial] at hh
  have hform : q ⬝ᵥ (M *ᵥ q) = c-q ⬝ᵥ (H *ᵥ q) := by
    simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,hq]
  rw [hform] at hh
  linarith

end D5.S3.Quantum.Measurement.HigherUnbiased.WeightedDavenportCore
