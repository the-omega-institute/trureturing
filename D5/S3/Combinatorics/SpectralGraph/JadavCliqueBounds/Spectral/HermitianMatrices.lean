/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/HermitianMatrices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/HermitianMatrices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.PosDef]
   utility: none
   digest: Ordered matrix spectra and positive energies under Hermitian perturbations. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.RankOneInterlacing
import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.PositiveEnergy
import Mathlib.Analysis.Matrix.PosDef

/-! Ordered matrix spectra and positive energies under Hermitian perturbations. -/

open Matrix Module
open WithLp (toLp ofLp)
open D5.S3.SpectralTopology.HermitianEigenvaluePerturbation
  (exists_submodule_forall_unit_eigenvalue_le_re_inner exists_unit_vector_re_inner_le_eigenvalue)
open scoped InnerProductSpace
namespace Jadav42427
noncomputable section

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}

def sortedEig {𝕜 : Type*} [RCLike 𝕜] {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : M.IsHermitian) (i : Fin n) : ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace_fin i

theorem sortedEig_eq_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) (i : Fin n) :
    sortedEig hM i = hM.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) := by
  have aux (h : (Matrix.toEuclideanLin M).IsSymmetric) {k l : ℕ}
      (hk : finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = k)
      (hl : finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = l) (e : k = l) (j : Fin k) :
      h.eigenvalues hk j = h.eigenvalues hl (j.cast e) := by
    cases e
    rfl
  exact aux _ _ _ _ _

theorem sum_sortedEig {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (sortedEig hM i) = ∑ i, f (hM.eigenvalues i) := by
  simp only [sortedEig_eq_eigenvalues₀, Matrix.IsHermitian.eigenvalues]
  let f' := fun j => f (hM.eigenvalues₀ j)
  exact ((finCongr (Fintype.card_fin n).symm).sum_comp f').trans
    (((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm).sum_comp f').symm

theorem sortedEig_antitone {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) : Antitone (sortedEig hM) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues_antitone _

theorem trace_pow_eq_sortedMoment {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) (k : ℕ) :
    RCLike.re ((M^k).trace) = moment (sortedEig hM) k := by
  rw [trace_pow_eq_moment hM, RCLike.ofReal_re, moment, moment,
    sum_sortedEig hM (fun x => x ^ k)]

theorem sortedEig_nonneg
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (i : Fin n) :
    0 ≤ sortedEig hM.isHermitian i := by
  rw [sortedEig_eq_eigenvalues₀]
  simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using
    hM.eigenvalues_nonneg
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
        (i.cast (Fintype.card_fin n).symm))

def allOnes : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => 1

theorem allOnes_eq_vecMulVec :
    (allOnes : Matrix (Fin n) (Fin n) ℂ) = vecMulVec 1 (star 1) := by
  ext i j
  simp [allOnes, vecMulVec]

theorem allOnes_hermitian : (allOnes : Matrix (Fin n) (Fin n) ℂ).IsHermitian := by
  ext i j
  simp [allOnes]

theorem isHermitian_real_smul (hA : A.IsHermitian) (a : ℝ) :
    ((a : ℂ) • A).IsHermitian :=
  hA.smul (by simp [IsSelfAdjoint])

theorem matrix_ones_interlacing (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a : ℝ) (ha : 0 ≤ a) (hB₀ : B = A + (a : ℂ) • allOnes) :
    (∀ i, sortedEig hA i ≤ sortedEig hB i) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → sortedEig hB j ≤ sortedEig hA i) := by
  apply rankOne_interlacing
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace_fin (toLp 2 1) a ha
  intro x
  apply WithLp.ofLp_injective 2
  simp only [hB₀, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.add_mulVec, Matrix.smul_mulVec, WithLp.ofLp_add, WithLp.ofLp_smul,
    EuclideanSpace.inner_eq_star_dotProduct, allOnes_eq_vecMulVec, Matrix.vecMulVec_mulVec]
  rw [dotProduct_comm (ofLp x)]
  rw [op_smul_eq_smul]

theorem matrix_affine_eigenvalues (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a b : ℝ) (ha : 0 ≤ a) (h : B = (a : ℂ) • A + (b : ℂ) • 1) (i : Fin n) :
    sortedEig hB i = a * sortedEig hA i + b := by
  let hA' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hB' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hq (x : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1) :
      RCLike.re ⟪Matrix.toEuclideanLin B x, x⟫_ℂ =
        a * RCLike.re ⟪Matrix.toEuclideanLin A x, x⟫_ℂ + b := by
    have hLin : Matrix.toEuclideanLin B =
        (a : ℂ) • Matrix.toEuclideanLin A + (b : ℂ) • LinearMap.id := by
      rw [h]
      change
        Matrix.toLpLin 2 2 ((a : ℂ) • A + (b : ℂ) • 1) =
          (a : ℂ) • Matrix.toLpLin 2 2 A + (b : ℂ) • LinearMap.id
      rw [map_add, map_smul, map_smul, Matrix.toLpLin_one]
    rw [hLin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.id_apply, inner_add_left, map_add, inner_smul_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hx]
    simp
  change hB'.eigenvalues finrank_euclideanSpace_fin i =
    a * hA'.eigenvalues finrank_euclideanSpace_fin i + b
  apply le_antisymm
  · obtain ⟨V, hV, hlow⟩ :=
      exists_submodule_forall_unit_eigenvalue_le_re_inner
        hB' finrank_euclideanSpace_fin i
    obtain ⟨x, hxV, hx, hup⟩ :=
      exists_unit_vector_re_inner_le_eigenvalue
        hA' finrank_euclideanSpace_fin i V hV
    have hlow_x := hlow x hxV hx
    rw [hq x hx] at hlow_x
    exact hlow_x.trans (add_le_add_left (mul_le_mul_of_nonneg_left hup ha) b)
  · obtain ⟨V, hV, hlow⟩ :=
      exists_submodule_forall_unit_eigenvalue_le_re_inner
        hA' finrank_euclideanSpace_fin i
    obtain ⟨x, hxV, hx, hup⟩ :=
      exists_unit_vector_re_inner_le_eigenvalue
        hB' finrank_euclideanSpace_fin i V hV
    rw [hq x hx] at hup
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (hlow x hxV hx) ha) b).trans hup

theorem sortedEig_ofReal {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hC : (M.map Complex.ofReal).IsHermitian) (i : Fin n) :
    sortedEig hC i = sortedEig hM i := by
  have hchar : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M Complex.ofRealHom
  have hroots := congrArg (fun p : Polynomial ℂ => p.roots.map Complex.re) hchar
  change ((M.map Complex.ofReal).charpoly.roots.map Complex.re) =
    ((M.charpoly.map Complex.ofRealHom).roots.map Complex.re) at hroots
  rw [hM.splits_charpoly.roots_map] at hroots
  conv_rhs at hroots =>
    rw [Multiset.map_map]
    change M.charpoly.roots.map (fun x : ℝ => x)
    rw [Multiset.map_id']
  have hl := congrArg (fun t : Multiset ℝ => t.sort (· ≥ ·)) hroots
  have hReal : M.charpoly.roots.sort (· ≥ ·) = List.ofFn hM.eigenvalues₀ := by
    have hs := hM.sort_roots_charpoly_eq_eigenvalues₀
    change (M.charpoly.roots.map id).sort (· ≥ ·) = _ at hs
    exact (congrArg (fun t : Multiset ℝ => t.sort (· ≥ ·)) (Multiset.map_id _)).symm.trans hs
  have hComplex : ((M.map Complex.ofReal).charpoly.roots.map Complex.re).sort (· ≥ ·) =
      List.ofFn hC.eigenvalues₀ := hC.sort_roots_charpoly_eq_eigenvalues₀
  change ((M.map Complex.ofReal).charpoly.roots.map Complex.re).sort (· ≥ ·) =
    M.charpoly.roots.sort (· ≥ ·) at hl
  rw [hComplex, hReal, List.ofFn_inj] at hl
  simp only [sortedEig_eq_eigenvalues₀, hl]

theorem trace_pow_ofReal (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ((M.map Complex.ofReal)^k).trace.re = (M^k).trace := by
  change ((Complex.ofRealHom.mapMatrix M)^k).trace.re = _
  rw [← map_pow]
  exact congrArg Complex.re ((AddMonoidHom.map_trace Complex.ofRealHom (M^k)).symm)

end
end Jadav42427
