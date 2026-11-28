/- GID: D5/S3/HilbertOperators/PrincipalMinorSpectralReadout
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/PrincipalMinorSpectralReadout
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A principal minor gives an eigenvector coordinate at a simple eigenvalue. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Derivative
import OmegaBuild.Commands

/-!
Boundary-coordinate weights from characteristic polynomials of principal minors.
-/

compile_only_with_mathlib

namespace D5.S3.HilbertOperators.PrincipalMinorSpectralReadout

open Matrix Polynomial Unitary
open scoped Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem adjugate_unitary (U : unitary (Matrix m m ℂ)) :
    (U : Matrix m m ℂ).adjugate = (U : Matrix m m ℂ).det • star (U : Matrix m m ℂ) := by
  calc
    _ = (star (U : Matrix m m ℂ) * (U : Matrix m m ℂ)) *
        (U : Matrix m m ℂ).adjugate := by rw [Unitary.coe_star_mul_self, one_mul]
    _ = star (U : Matrix m m ℂ) * ((U : Matrix m m ℂ).det • 1) := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate]
    _ = _ := by rw [Matrix.mul_smul, Matrix.mul_one]

private theorem adjugate_unitary_conj (U : unitary (Matrix m m ℂ)) (D : Matrix m m ℂ) :
    ((U : Matrix m m ℂ) * D * star (U : Matrix m m ℂ)).adjugate =
      (U : Matrix m m ℂ) * D.adjugate * star (U : Matrix m m ℂ) := by
  have hdet : (star (U : Matrix m m ℂ)).det * (U : Matrix m m ℂ).det = 1 := by
    rw [← Matrix.det_mul, Unitary.coe_star_mul_self, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    ← Unitary.coe_star, adjugate_unitary (star U), adjugate_unitary U,
    Unitary.coe_star, star_star, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hdet, one_smul]

private theorem eigenvalue_derivative_eq_prod {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (k : m) :
    H.charpoly.derivative.eval (hH.eigenvalues k : ℂ) =
      ∏ j ∈ Finset.univ.erase k, ((hH.eigenvalues k : ℂ) - hH.eigenvalues j) := by
  classical
  let q : ℂ[X] := ∏ j ∈ Finset.univ.erase k, (X - C (hH.eigenvalues j : ℂ))
  have hsplit : H.charpoly = q * (X - C (hH.eigenvalues k : ℂ)) := by
    rw [hH.charpoly_eq]
    exact (Finset.prod_erase_mul _ _ (Finset.mem_univ k)).symm
  rw [hsplit, Polynomial.derivative_mul]
  simp [q, Polynomial.eval_prod]

/-- At a simple eigenvalue the shifted matrix's adjugate is the spectral projector
multiplied by the derivative of the characteristic polynomial. -/
private theorem adjugate_at_eigenvalue {H : Matrix m m ℂ} (hH : H.IsHermitian) (k : m) :
    (algebraMap ℂ (Matrix m m ℂ) (hH.eigenvalues k : ℂ) - H).adjugate =
      H.charpoly.derivative.eval (hH.eigenvalues k : ℂ) •
        (fun i j => ⇑(hH.eigenvectorBasis k) i * star (⇑(hH.eigenvectorBasis k) j)) := by
  classical
  let U := hH.eigenvectorUnitary
  let d (j : m) : ℂ := (hH.eigenvalues k : ℂ) - hH.eigenvalues j
  let P : Matrix m m ℂ := diagonal (Pi.single k 1)
  let a : ℂ := ∏ j ∈ Finset.univ.erase k, d j
  have hd : (diagonal d).adjugate = a • P := by
    change (diagonal d).adjugate = a • diagonal (Pi.single k 1)
    rw [Matrix.adjugate_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    by_cases hi : i = k
    · subst i
      simp [a]
    · have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
      rw [Finset.prod_eq_zero hk (by simp [d])]
      simp [Pi.single_eq_of_ne hi]
  have hconj : algebraMap ℂ (Matrix m m ℂ) (hH.eigenvalues k : ℂ) - H =
      (U : Matrix m m ℂ) * diagonal d * star (U : Matrix m m ℂ) := by
    have h : H = conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ hH.eigenvalues)) :=
      hH.spectral_theorem
    have ha : algebraMap ℂ (Matrix m m ℂ) (hH.eigenvalues k : ℂ) =
        conjStarAlgAut ℂ _ U (algebraMap ℂ (Matrix m m ℂ) (hH.eigenvalues k : ℂ)) :=
      ((conjStarAlgAut ℂ _ U).toAlgEquiv.commutes _).symm
    conv_lhs => arg 2; rw [h]
    rw [ha, ← map_sub, conjStarAlgAut_apply, Matrix.algebraMap_eq_diagonal, ← Matrix.diagonal_sub]
    rfl
  rw [hconj, adjugate_unitary_conj, hd, Matrix.mul_smul, Matrix.smul_mul,
    eigenvalue_derivative_eq_prod]
  change a • ((U : Matrix m m ℂ) * P * star (U : Matrix m m ℂ)) = a • _
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [P, Matrix.mul_diagonal]
  rw [Finset.sum_eq_single k]
  · simp [U]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

/-- The principal-minor characteristic polynomial determines the squared boundary
readout of a unit eigenvector at a simple eigenvalue. -/
theorem charpoly_delete_eval_at_simple_eigenvalue {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hH : H.IsHermitian)
    (k i : Fin (n + 1)) (hSimple : ∀ j ≠ k, hH.eigenvalues j ≠ hH.eigenvalues k) :
    let x : ℂ := hH.eigenvalues k
    let u := hH.eigenvectorBasis k
    H.charpoly.derivative.eval x ≠ 0 ∧
      (H.submatrix i.succAbove i.succAbove).charpoly.eval x =
        H.charpoly.derivative.eval x * (star (⇑u i) * ⇑u i) := by
  dsimp
  constructor
  · rw [eigenvalue_derivative_eq_prod hH k]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (by exact_mod_cast (hSimple j (Finset.ne_of_mem_erase hj)).symm)
  · have he := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => M i i)
      (adjugate_at_eigenvalue hH k)
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at he
    have hsign : (-1 : ℂ) ^ ((i : ℕ) + i) = 1 := by
      rw [pow_add, ← pow_two, ← pow_mul, mul_comm]
      simp
    rw [hsign, one_mul] at he
    rw [Matrix.eval_charpoly]
    have hsub : (algebraMap ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        (hH.eigenvalues k : ℂ) - H).submatrix i.succAbove i.succAbove =
        algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (hH.eigenvalues k : ℂ) -
          H.submatrix i.succAbove i.succAbove := by
      simp [Matrix.algebraMap_eq_diagonal, Matrix.submatrix_sub, Matrix.submatrix_diagonal,
        Fin.succAbove_right_injective]
    rw [hsub] at he
    let u := hH.eigenvectorBasis k
    change _ = H.charpoly.derivative.eval (hH.eigenvalues k : ℂ) *
      (⇑u i * star (⇑u i)) at he
    rwa [mul_comm (⇑u i) (star (⇑u i))] at he

end D5.S3.HilbertOperators.PrincipalMinorSpectralReadout
