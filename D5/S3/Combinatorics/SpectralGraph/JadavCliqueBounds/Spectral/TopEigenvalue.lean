/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/TopEigenvalue
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/TopEigenvalue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Moment bounds on the top adjacency eigenvalue. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.GraphSpectra

/-! Moment bounds on the top adjacency eigenvalue. -/

open Matrix Module
open scoped InnerProductSpace Classical
namespace Jadav42427
open D5.S3.SpectralTopology.HermitianEigenvaluePerturbation
noncomputable section

variable {n : ℕ}

theorem fourthRoot_fourth (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (Real.sqrt x))^4 = x := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

theorem sortedEig_abs_le_fourth (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (i : Fin n) : |sortedEig hA i| ≤ Real.sqrt (Real.sqrt ((A^4).trace.re)) := by
  have htr : (A^4).trace.re = moment (sortedEig hA) 4 := trace_pow_eq_sortedMoment hA 4
  have h4 : |sortedEig hA i|^4 ≤ (A^4).trace.re := by
    rw [htr, moment, pow_abs, abs_of_nonneg (by positivity)]
    exact Finset.single_le_sum
      (fun j _ => by positivity : ∀ j ∈ Finset.univ, 0 ≤ sortedEig hA j ^ 4)
      (Finset.mem_univ i)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Real.sqrt_nonneg _)
  rwa [fourthRoot_fourth _ ((by positivity : 0 ≤ |sortedEig hA i|^4).trans h4)]

theorem matrix_add_eigenvalue_error (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    |sortedEig (hA.add hB) i - sortedEig hB i| ≤ Real.sqrt (Real.sqrt ((A^4).trace.re)) := by
  let r := Real.sqrt (Real.sqrt ((A^4).trace.re))
  let E := EuclideanSpace ℂ (Fin n)
  have hr (x : E) (hx : ‖x‖ = 1) :
      |RCLike.re ⟪A.toEuclideanLin x, x⟫_ℂ| ≤ r := by
    let h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := h.eigenvectorBasis finrank_euclideanSpace_fin
    rw [re_inner_apply_self_eq_sum_eigenvalues_mul_sq h finrank_euclideanSpace_fin]
    calc
      _ ≤ ∑ j, |h.eigenvalues finrank_euclideanSpace_fin j * ‖b.repr x j‖^2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, r * ‖b.repr x j‖^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (a := ‖b.repr x j‖ ^ 2) (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (sortedEig_abs_le_fourth A hA j) (sq_nonneg _)
      _ = r := by rw [← Finset.mul_sum, sum_sq_norm_repr_eq_sq_norm, hx, one_pow, mul_one]
  have hq (x : E) : RCLike.re ⟪(A + B).toEuclideanLin x, x⟫_ℂ =
      RCLike.re ⟪A.toEuclideanLin x, x⟫_ℂ + RCLike.re ⟪B.toEuclideanLin x, x⟫_ℂ := by
    change RCLike.re ⟪(Matrix.toLpLin 2 2 (A+B)) x, x⟫_ℂ = _
    rw [map_add, LinearMap.add_apply, inner_add_left, map_add]
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hd (h : (A+B).IsHermitian) :
      sortedEig h i = hS.eigenvalues finrank_euclideanSpace_fin i := rfl
  have he : sortedEig hB i = hT.eigenvalues finrank_euclideanSpace_fin i := rfl
  rw [hd, he, abs_le]
  constructor
  · obtain ⟨V, hV, hlo⟩ := exists_submodule_forall_unit_eigenvalue_le_re_inner
      hT finrank_euclideanSpace_fin i
    obtain ⟨x, hxV, hx, hup⟩ := exists_unit_vector_re_inner_le_eigenvalue
      hS finrank_euclideanSpace_fin i V hV
    have hlow := hlo x hxV hx
    change RCLike.re ⟪(A+B).toEuclideanLin x, x⟫_ℂ ≤ _ at hup
    rw [hq] at hup
    linarith [(abs_le.mp (hr x hx)).1]
  · obtain ⟨V, hV, hlo⟩ := exists_submodule_forall_unit_eigenvalue_le_re_inner
      hS finrank_euclideanSpace_fin i
    obtain ⟨x, hxV, hx, hup⟩ := exists_unit_vector_re_inner_le_eigenvalue
      hT finrank_euclideanSpace_fin i V hV
    have hlow := hlo x hxV hx
    change _ ≤ RCLike.re ⟪(A+B).toEuclideanLin x, x⟫_ℂ at hlow
    rw [hq] at hlow
    linarith [(abs_le.mp (hr x hx)).2]

theorem trace_allOnes :
    (allOnes : Matrix (Fin n) (Fin n) ℂ).trace = n := by
  simp [Matrix.trace, Matrix.diag, allOnes]

theorem sortedEig_allOnes_top :
    sortedEig (allOnes_hermitian (n := n+1)) 0 = ((n+1 : ℕ) : ℝ) := by
  have hz i : sortedEig (Matrix.isHermitian_zero (n := Fin (n+1)) (α := ℂ)) i = 0 := by
    simpa using matrix_affine_eigenvalues (allOnes_hermitian (n := n+1))
      Matrix.isHermitian_zero 0 0 (le_refl _) (by simp) i
  obtain ⟨hlo, hhi⟩ := matrix_ones_interlacing Matrix.isHermitian_zero
    (allOnes_hermitian (n := n+1)) 1 zero_le_one (by simp)
  have ht (i : Fin n) : sortedEig (allOnes_hermitian (n := n+1)) i.succ = 0 :=
    le_antisymm ((hhi i.castSucc i.succ rfl).trans_eq (hz _))
      ((hz _).symm.le.trans (hlo _))
  have hsum := trace_pow_eq_sortedMoment (allOnes_hermitian (n := n+1)) 1
  simpa [pow_one, trace_allOnes, moment, Fin.sum_univ_succ, ht] using hsum.symm

theorem adjacency_top_error (G : SimpleGraph (Fin (n + 1))) (p : ℝ) (hp : 0 ≤ p) :
    |adjEigs G 0 - (n : ℝ)*p| ≤ Real.sqrt (Real.sqrt (((centeredAdj G p)^4).trace.re)) := by
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := (p : ℂ) • allOnes + ((-p : ℝ) : ℂ) • 1
  have hB : B.IsHermitian := (isHermitian_real_smul allOnes_hermitian p).add
    (isHermitian_real_smul isHermitian_one (-p))
  have hb : sortedEig hB 0 = (n : ℝ)*p := by
    rw [matrix_affine_eigenvalues allOnes_hermitian hB p (-p) hp rfl, sortedEig_allOnes_top,
      Nat.cast_add, Nat.cast_one]
    ring
  have hsum : centeredAdj G p + B = G.adjMatrix ℂ := by
    simp only [centeredAdj, B, smul_sub, Complex.ofReal_neg, neg_smul]
    abel
  have hs : ∀ h : (centeredAdj G p + B).IsHermitian, sortedEig h 0 = adjEigs G 0 := by
    rw [hsum]
    exact fun _ => adjEigs_complex G 0
  have h := matrix_add_eigenvalue_error _ B (centeredAdj_hermitian G p) hB 0
  rwa [hs, hb] at h

theorem trace_centeredLap (G : SimpleGraph (Fin n)) (p : ℝ) :
    (centeredLap G p).trace.re = (G.lapMatrix ℝ).trace - p * ((n : ℝ)^2 - n) := by
  rw [centeredLap, trace_sub, trace_smul, trace_sub, trace_smul, trace_one,
    trace_allOnes, Fintype.card_fin, lapMatrix_complex G]
  have hmap : ((G.lapMatrix ℝ).map Complex.ofReal).trace = ((G.lapMatrix ℝ).trace : ℂ) :=
    (AddMonoidHom.map_trace Complex.ofRealHom _).symm
  rw [hmap]
  simp [smul_eq_mul, Complex.mul_re, pow_two]

end
end Jadav42427
