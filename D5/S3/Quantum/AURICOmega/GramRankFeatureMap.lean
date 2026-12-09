/- GID: D5/S3/Quantum/AURICOmega/GramRankFeatureMap
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/GramRankFeatureMap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite Gram rank at most r is equivalent to a feature map into Euclidean r-space. -/

import D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
import D5.S3.LinearAlgebra.RealGramFeatureMap
import Mathlib.Analysis.InnerProductSpace.Reproducing

/-! Finite-rank feature maps for the reading of a ternary comparison structure.

The reading of a ternary comparison structure is a symmetric real kernel with nonnegative finite
Gram forms. Its finite Gram matrices all have rank at most `r` exactly when it is the Gram kernel
of a map into Euclidean `r`-space. The forward direction passes through the reproducing kernel
Hilbert space of the reading: a maximal linearly independent family of kernel functions has at
most `r` members and spans all kernel functions, and an orthonormal basis of that span, padded
by zero coordinates, gives the map. -/

open scoped InnerProductSpace

namespace D5.S3.Quantum.AURICOmega.GramRankFeatureMap

open D5.S3.Quantum.AURICOmega.TernaryComparisonGroup

/-- A real kernel viewed as a matrix of scalar operators on the real line. -/
private noncomputable def scalarKernel {M : Type*} (k : M → M → ℝ) :
    Matrix M M (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y => k x y • ContinuousLinearMap.id ℝ ℝ

/-- A symmetric real kernel whose finite Gram forms are nonnegative is a positive semidefinite
operator-valued kernel. -/
private theorem posSemidef_scalarKernel {M : Type*} (k : M → M → ℝ)
    (hsymm : ∀ x y : M, k x y = k y x)
    (hgram : ∀ (n : ℕ) (x : Fin n → M) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j)) :
    (scalarKernel k).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv => ?_⟩
  · ext x y
    simp [scalarKernel, Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id, hsymm x y]
  · set e := vv.support.equivFin
    let x : Fin vv.support.card → M := fun i => (e.symm i : M)
    have hsum : ∀ g : M → ℝ, ∑ a ∈ vv.support, g a = ∑ i, g (x i) := fun g => by
      rw [← Finset.sum_coe_sort]
      exact (e.symm.sum_comp (fun a : vv.support => g a)).symm
    simp only [scalarKernel, Matrix.of_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, Finsupp.sum, RCLike.re_to_real,
      RCLike.inner_apply, conj_trivial]
    rw [hsum]
    simp_rw [hsum]
    refine (hgram _ x fun i => vv (x i)).trans_eq
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [hsymm (x j) (x i)]
    ring

/-- For the reading of a ternary comparison structure, every finite Gram matrix has rank at most
`r` if and only if the reading is the Gram kernel of a map into Euclidean `r`-space. -/
theorem gramRankLE_iff_hasFeatureRank {M : Type*} (C : TernaryComparison M) (r : ℕ) :
    C.GramRankLE r ↔ C.HasFeatureRank r := by
  constructor
  · intro h
    have : Fact (scalarKernel C.kappa).PosSemidef :=
      ⟨posSemidef_scalarKernel C.kappa C.kappa_symm C.kappa_gram_nonneg⟩
    let ψ : M → RKHS.OfKernel (scalarKernel C.kappa) := fun x => RKHS.kerFun _ x 1
    have hψ : ∀ x y : M, ⟪ψ x, ψ y⟫_ℝ = C.kappa x y := by
      intro x y
      rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel]
      simp [scalarKernel, C.kappa_symm y x]
    obtain ⟨φ, hφ⟩ := D5.S3.LinearAlgebra.RealGramFeatureMap.exists_euclidean_of_gram_rank_le ψ r
      fun n x => by
        have hG : Matrix.gram ℝ (ψ ∘ x) = Matrix.of fun i j => C.kappa (x i) (x j) := by
          ext i j
          simp [Matrix.gram_apply, hψ]
        rw [hG]
        exact h n x
    exact ⟨φ, fun x y => ((hφ x y).trans (hψ x y)).symm⟩
  · rintro ⟨φ, hφ⟩ n x
    have hG : (Matrix.of fun i j : Fin n => C.kappa (x i) (x j)) = Matrix.gram ℝ (φ ∘ x) := by
      ext i j
      simp [Matrix.gram_apply, hφ]
    rw [hG, Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin r) ℝ)]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)

/-- Feature rank is monotone: a feature map into Euclidean `r`-space gives one into Euclidean
`s`-space for every `s ≥ r`. -/
theorem hasFeatureRank_mono {M : Type*} {C : TernaryComparison M} {r s : ℕ} (hrs : r ≤ s)
    (h : C.HasFeatureRank r) : C.HasFeatureRank s := by
  rw [← gramRankLE_iff_hasFeatureRank] at h ⊢
  exact fun n x => (h n x).trans hrs

end D5.S3.Quantum.AURICOmega.GramRankFeatureMap
