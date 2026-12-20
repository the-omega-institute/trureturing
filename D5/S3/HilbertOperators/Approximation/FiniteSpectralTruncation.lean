/- GID: D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/Approximation/FiniteSpectralTruncation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite spectral truncation and singular-value windows over RCLike. -/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.SingularValues

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The finite argument from KyFanTriangle is adapted to RCLike, with one
spectral prefix supplying the rank competitors and the singular-value windows.
The adapted proof carries the original copyright (c) 2026 Kitware, Inc.
Released under Apache 2.0 as described in the repository LICENSE. -/

namespace D5.S3.HilbertOperators.Approximation.FiniteSpectralTruncation

open ContinuousLinearMap Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

section Hilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private def rightBasis (T : E →L[𝕜] F) :=
  T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

private def leadingSpace (T : E →L[𝕜] F) (k : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (rightBasis T '' {i | (i : ℕ) < k})

private theorem finrank_leadingSpace (T : E →L[𝕜] F) (k : ℕ) :
    finrank 𝕜 (leadingSpace T k) = min (finrank 𝕜 E) k := by
  classical
  let I : Finset (Fin (finrank 𝕜 E)) := Finset.univ.filter fun i => (i : ℕ) < k
  have hI : (I : Set (Fin (finrank 𝕜 E))) =
      {i : Fin (finrank 𝕜 E) | (i : ℕ) < k} := by
    ext i
    simp [I]
  rw [leadingSpace, ← hI, Set.image_eq_range]
  have h := finrank_span_eq_card
    ((rightBasis T).orthonormal.linearIndependent.comp
      (Subtype.val : ↥(I : Set (Fin (finrank 𝕜 E))) → Fin (finrank 𝕜 E))
      Subtype.val_injective)
  refine h.trans ?_
  calc
    Fintype.card ↥(I : Set (Fin (finrank 𝕜 E))) = I.card :=
      Fintype.card_of_subtype I (fun _ => Iff.rfl)
    _ = min (finrank 𝕜 E) k := Fin.card_filter_val_lt

private theorem sum_sq_repr (T : E →L[𝕜] F) (x : E) :
    ∑ i, ‖(rightBasis T).repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [OrthonormalBasis.repr_apply_apply]
  exact (rightBasis T).sum_sq_norm_inner_right x

private theorem sq_norm_apply (T : E →L[𝕜] F) (x : E) :
    ‖T x‖ ^ 2 =
      ∑ i : Fin (finrank 𝕜 E),
        T.toLinearMap.singularValues i ^ 2 * ‖(rightBasis T).repr x i‖ ^ 2 := by
  let A := T.toLinearMap
  let G := A.adjoint ∘ₗ A
  let hG : G.IsSymmetric := A.isSymmetric_adjoint_comp_self
  let b := rightBasis T
  have hinner : ⟪G x, x⟫_𝕜 = (↑(‖T x‖ ^ 2) : 𝕜) := by
    rw [show G x = A.adjoint (A x) from rfl, LinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    rfl
  have hexpand :
      ⟪G x, x⟫_𝕜 =
        (↑(∑ i : Fin (finrank 𝕜 E), hG.eigenvalues rfl i * ‖b.repr x i‖ ^ 2) : 𝕜) := by
    rw [← b.repr.inner_map_map (G x) x, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, show b.repr (G x) i =
      (hG.eigenvalues rfl i : 𝕜) * b.repr x i from hG.eigenvectorBasis_apply_self_apply rfl x i,
      map_mul, RCLike.conj_ofReal, mul_left_comm, RCLike.mul_conj]
  refine (RCLike.ofReal_injective (hinner.symm.trans hexpand)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.toLinearMap.sq_singularValues_fin rfl i]

private theorem repr_zero_of_mem_leadingSpace (T : E →L[𝕜] F) {k : ℕ}
    {x : E} (hx : x ∈ leadingSpace T k) {i : Fin (finrank 𝕜 E)} (hi : k ≤ i) :
    (rightBasis T).repr x i = 0 := by
  let b := (rightBasis T).toBasis
  have h := b.repr_support_subset_of_mem_span {i | (i : ℕ) < k} hx
  exact Finsupp.notMem_support_iff.mp fun hmem => (Nat.not_lt_of_ge hi) (h hmem)

/-- The truncation retains the first `k` eigenvectors of `T†T` on the source. -/
def truncate (T : E →L[𝕜] F) (k : ℕ) : E →L[𝕜] F :=
  T ∘L (leadingSpace T k).starProjection

theorem finrank_truncate_le (T : E →L[𝕜] F) (k : ℕ) :
    finrank 𝕜 (truncate T k).range ≤ k := by
  let W := leadingSpace T k
  let U : W →ₗ[𝕜] F := T.toLinearMap.comp W.subtype
  have hcomp : (truncate T k).toLinearMap =
      U.comp W.orthogonalProjectionOnto.toLinearMap := rfl
  change finrank 𝕜 (truncate T k).toLinearMap.range ≤ k
  rw [hcomp]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    (U.finrank_range_le.trans ((finrank_leadingSpace T k).le.trans (Nat.min_le_right _ _)))

/-- Every rank-`≤ k` competitor has error at least the zero-based value `σ k`. -/
theorem singularValue_le_rankError (T R : E →L[𝕜] F) {k : ℕ}
    (hR : finrank 𝕜 R.range ≤ k) : T.toLinearMap.singularValues k ≤ ‖T - R‖ := by
  by_cases hk : finrank 𝕜 E ≤ k
  · rw [T.toLinearMap.singularValues_of_finrank_le hk]
    exact norm_nonneg _
  let W := leadingSpace T (k + 1)
  let S : W →ₗ[𝕜] F := R.toLinearMap.comp W.subtype
  have hW : finrank 𝕜 W = k + 1 := by
    rw [finrank_leadingSpace T (k + 1), min_eq_right (by omega)]
  have hS : finrank 𝕜 S.range ≤ k :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hR
  have hker : S.ker ≠ ⊥ := by
    intro hbot
    have h := S.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero, hW] at h
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hzpos : 0 < ‖(z : E)‖ := norm_pos_iff.mpr (by simpa using hz0)
  have hRz : R (z : E) = 0 := LinearMap.mem_ker.mp hz
  have hsq : (T.toLinearMap.singularValues k * ‖(z : E)‖) ^ 2 ≤ ‖T (z : E)‖ ^ 2 := by
    rw [mul_pow, ← sum_sq_repr T (z : E), Finset.mul_sum, sq_norm_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) ≤ k
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (T.toLinearMap.singularValues_nonneg k)
          (T.toLinearMap.singularValues_antitone hi) _) (sq_nonneg _)
    · rw [repr_zero_of_mem_leadingSpace T z.property (i := i) (by omega)]
      simp
  have herror : ‖T (z : E)‖ ≤ ‖T - R‖ * ‖(z : E)‖ := by
    simpa only [sub_apply, hRz, sub_zero] using (T - R).le_opNorm (z : E)
  exact le_of_mul_le_mul_right ((le_of_sq_le_sq hsq (norm_nonneg _)).trans herror) hzpos

/-- The operator-norm error of the displayed truncation attains the lower bound. -/
theorem norm_sub_truncate (T : E →L[𝕜] F) (k : ℕ) :
    ‖T - truncate T k‖ = T.toLinearMap.singularValues k := by
  refine le_antisymm ?_ (singularValue_le_rankError _ _ (finrank_truncate_le T k))
  let W := leadingSpace T k
  have hrem : T - truncate T k = T ∘L Wᗮ.starProjection := by
    ext x
    change T x - T (W.starProjection x) = T (Wᗮ.starProjection x)
    rw [Submodule.starProjection_orthogonal_val, map_sub]
  rw [hrem]
  apply (T ∘L Wᗮ.starProjection).opNorm_le_bound (T.toLinearMap.singularValues_nonneg k)
  intro x
  let y := Wᗮ.starProjection x
  have hy : y ∈ Wᗮ := Wᗮ.starProjection_apply_mem x
  have hsq : ‖T y‖ ^ 2 ≤ (T.toLinearMap.singularValues k * ‖y‖) ^ 2 := by
    rw [mul_pow, ← sum_sq_repr T y, Finset.mul_sum, sq_norm_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · have hmem : rightBasis T i ∈ W := Submodule.subset_span ⟨i, hi, rfl⟩
      have hzero : (rightBasis T).repr y i = 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact (Submodule.mem_orthogonal W y).mp hy _ hmem
      simp [hzero]
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (T.toLinearMap.singularValues_nonneg i)
          (T.toLinearMap.singularValues_antitone (Nat.le_of_not_gt hi)) _) (sq_nonneg _)
  exact (le_of_sq_le_sq hsq (mul_nonneg (T.toLinearMap.singularValues_nonneg k)
    (norm_nonneg y))).trans
      (mul_le_mul_of_nonneg_left (Wᗮ.norm_starProjection_apply_le x)
        (T.toLinearMap.singularValues_nonneg k))

theorem truncate_zero (T : E →L[𝕜] F) : truncate T 0 = 0 := by
  have h : leadingSpace T 0 = ⊥ := by simp [leadingSpace]
  ext x
  have hx := (leadingSpace T 0).starProjection_apply_mem x
  have hz : (leadingSpace T 0).starProjection x = 0 := by simpa only [h, Submodule.mem_bot] using hx
  change T ((leadingSpace T 0).starProjection x) = 0
  rw [hz, map_zero]

/-- Difference inequality for all zero-based indices, including the zero extension. -/
theorem singularValue_sub_le (A B : E →L[𝕜] F) (k l : ℕ) :
    (A - B).toLinearMap.singularValues (k + l) ≤
      A.toLinearMap.singularValues k + B.toLinearMap.singularValues l := by
  let R := truncate A k
  let S := truncate B l
  have hRS : finrank 𝕜 (R - S).range ≤ k + l := by
    have hRange : (R - S).range ≤ R.range ⊔ S.range := by
      change (R.toLinearMap - S.toLinearMap).range ≤ _
      rw [sub_eq_add_neg, ← LinearMap.range_neg S.toLinearMap]
      exact LinearMap.range_add_le _ _
    exact ((Submodule.finrank_mono hRange).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans
        (Nat.add_le_add (finrank_truncate_le A k) (finrank_truncate_le B l))
  calc
    _ ≤ ‖(A - B) - (R - S)‖ := singularValue_le_rankError _ _ hRS
    _ = ‖(A - R) - (B - S)‖ := by congr 1; abel
    _ ≤ ‖A - R‖ + ‖B - S‖ := norm_sub_le _ _
    _ = _ := by simp only [R, S, norm_sub_truncate]

private theorem prefix_mono (T : E →L[𝕜] F) : Monotone (leadingSpace T) := by
  intro a b hab
  exact Submodule.span_mono (Set.image_mono (fun _ hi => lt_of_lt_of_le hi hab))

/-- For nested subspaces, the difference of the two orthogonal projections projects onto the
orthogonal complement of the smaller space inside the larger one. -/
private theorem starProjection_sub_of_le {U V : Submodule 𝕜 E} (h : U ≤ V) :
    V.starProjection - U.starProjection = (Uᗮ ⊓ V).starProjection := by
  ext x
  change V.starProjection x - U.starProjection x = (Uᗮ ⊓ V).starProjection x
  have hp : U.starProjection (V.starProjection x) = U.starProjection x :=
    congrArg (fun f : E →L[𝕜] E => f x) (Submodule.starProjection_comp_starProjection_of_le h)
  symm
  apply (Uᗮ ⊓ V).eq_starProjection_of_mem_orthogonal
  · refine ⟨?_, V.sub_mem (V.starProjection_apply_mem x) (h (U.starProjection_apply_mem x))⟩
    rw [← hp]
    exact U.sub_starProjection_mem_orthogonal _
  · rw [show x - (V.starProjection x - U.starProjection x) =
      (x - V.starProjection x) + U.starProjection x by abel]
    apply (Uᗮ ⊓ V : Submodule 𝕜 E)ᗮ.add_mem
    · exact Submodule.orthogonal_le inf_le_right (V.sub_starProjection_mem_orthogonal x)
    · exact Submodule.orthogonal_le inf_le_left
        (Submodule.le_orthogonal_orthogonal _ (U.starProjection_apply_mem x))

/-- The singular terms in the zero-based interval `[a,b)`, with the natural zero extension. -/
def block (T : E →L[𝕜] F) (a b : ℕ) : E →L[𝕜] F :=
  truncate T b - truncate T a

private theorem block_eq_comp (T : E →L[𝕜] F) {a b : ℕ} (hab : a ≤ b) :
    block T a b = (T - truncate T a) ∘L ((leadingSpace T a)ᗮ ⊓ leadingSpace T b).starProjection := by
  let U := leadingSpace T a
  let V := leadingSpace T b
  let W := Uᗮ ⊓ V
  have hUV : U ≤ V := prefix_mono T hab
  have hW : U.IsOrtho W := (Submodule.isOrtho_iff_le.mpr (show W ≤ Uᗮ from inf_le_left)).symm
  change T ∘L V.starProjection - T ∘L U.starProjection =
    (T - T ∘L U.starProjection) ∘L W.starProjection
  rw [← comp_sub, starProjection_sub_of_le hUV, sub_comp, comp_assoc,
    hW.starProjection_comp_starProjection, comp_zero, sub_zero]

/-- The window has at most `b - a` singular terms and its operator norm is at most
the first singular value in the window. -/
private theorem block_rank_norm (T : E →L[𝕜] F) {a b : ℕ} (hab : a ≤ b) :
    finrank 𝕜 (block T a b).range ≤ b - a ∧
      ‖block T a b‖ ≤ T.toLinearMap.singularValues a := by
  let W := (leadingSpace T a)ᗮ ⊓ leadingSpace T b
  let R := T - truncate T a
  have hBlock : block T a b = R ∘L W.starProjection := block_eq_comp T hab
  have hW := Submodule.finrank_add_inf_finrank_orthogonal (prefix_mono T hab)
  rw [finrank_leadingSpace, finrank_leadingSpace] at hW
  have hDim : finrank 𝕜 W ≤ b - a := by
    change finrank 𝕜 ↥((leadingSpace T a)ᗮ ⊓ leadingSpace T b) ≤ b - a
    omega
  refine ⟨?_, ?_⟩
  · rw [hBlock]
    let S : W →ₗ[𝕜] F := R.toLinearMap.comp W.subtype
    change finrank 𝕜 (S.comp W.orthogonalProjectionOnto.toLinearMap).range ≤ b - a
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      (S.finrank_range_le.trans hDim)
  · rw [hBlock]
    calc
      _ ≤ ‖R‖ * ‖W.starProjection‖ := opNorm_comp_le _ _
      _ ≤ ‖R‖ * 1 := mul_le_mul_of_nonneg_left W.starProjection_norm_le (norm_nonneg _)
      _ = _ := by rw [mul_one, norm_sub_truncate]

/-- The first index of dyadic block `ℓ` in the zero-based singular-value list. -/
def blockStart (ℓ : ℕ) : ℕ := 2 ^ ℓ - 1

theorem blockStart_succ (ℓ : ℕ) : blockStart (ℓ + 1) = blockStart ℓ + 2 ^ ℓ := by
  have hp : 0 < (2 : ℕ) ^ ℓ := by positivity
  unfold blockStart
  rw [pow_succ]
  omega

/-- Dyadic singular-value block with nominal length `2^ℓ`. -/
def dyadicBlock (T : E →L[𝕜] F) (ℓ : ℕ) : E →L[𝕜] F :=
  block T (blockStart ℓ) (blockStart (ℓ + 1))

theorem dyadicBlock_rank_norm (T : E →L[𝕜] F) (ℓ : ℕ) :
    finrank 𝕜 (dyadicBlock T ℓ).range ≤ 2 ^ ℓ ∧
      ‖dyadicBlock T ℓ‖ ≤ T.toLinearMap.singularValues (blockStart ℓ) := by
  unfold dyadicBlock
  rw [blockStart_succ]
  simpa using block_rank_norm T (Nat.le_add_right (blockStart ℓ) (2 ^ ℓ))

/-- The sum of the first `L` dyadic blocks is the prefix of length `2^L - 1`. -/
private theorem sum_dyadicBlock (T : E →L[𝕜] F) (L : ℕ) :
    (∑ ℓ ∈ Finset.range L, dyadicBlock T ℓ) = truncate T (blockStart L) := by
  induction L with
  | zero => simp [blockStart, truncate_zero]
  | succ L ih => rw [Finset.sum_range_succ, ih, dyadicBlock, block, add_sub_cancel]

theorem norm_sub_sum_dyadicBlock (T : E →L[𝕜] F) (L : ℕ) :
    ‖T - ∑ ℓ ∈ Finset.range L, dyadicBlock T ℓ‖ = T.toLinearMap.singularValues (blockStart L) := by
  rw [sum_dyadicBlock, norm_sub_truncate]

end Hilbert

/-- The two consecutive zero-based indices needed for the real Schatten entropy estimate. -/
theorem matrix_singularValue_pair_sub_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℝ) (j : ℕ) :
    (A - B).toEuclideanLin.singularValues (2 * j + 1) ≤
        (A - B).toEuclideanLin.singularValues (2 * j) ∧
      (A - B).toEuclideanLin.singularValues (2 * j) ≤
        A.toEuclideanLin.singularValues j + B.toEuclideanLin.singularValues j := by
  let A' := LinearMap.toContinuousLinearMap A.toEuclideanLin
  let B' := LinearMap.toContinuousLinearMap B.toEuclideanLin
  have hSub : (A' - B').toLinearMap = (A - B).toEuclideanLin := by
    rw [map_sub]
    rfl
  refine ⟨(A - B).toEuclideanLin.singularValues_antitone (Nat.le_succ _), ?_⟩
  have h := singularValue_sub_le A' B' j j
  rw [hSub] at h
  simpa only [A', B', LinearMap.coe_toContinuousLinearMap, two_mul] using h

end
end D5.S3.HilbertOperators.Approximation.FiniteSpectralTruncation
