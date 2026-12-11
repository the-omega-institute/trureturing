/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank drop and transport for independent zero Jordan chains. -/

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank drop and transport for independent zero Jordan chains. -/

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- Restricting the operator to its image identifies the rank drop with the space
of vectors in both the image and kernel. -/
private theorem finrank_range_sub_finrank_range_sq [FiniteDimensional K V] (B : Module.End K V) :
    Module.finrank K B.range - Module.finrank K (B ^ 2).range =
      Module.finrank K ↥(B.range ⊓ B.ker) := by
  have hr : (B.domRestrict B.range).range = (B ^ 2).range := by
    rw [LinearMap.range_domRestrict, pow_two, Module.End.mul_eq_comp, LinearMap.range_comp]
  have hk : (B.domRestrict B.range).ker = (B.range ⊓ B.ker).comap B.range.subtype := by
    change (B.comp B.range.subtype).ker = _
    rw [LinearMap.ker_comp, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  have h := (B.domRestrict B.range).finrank_range_add_finrank_ker
  rw [hr, hk, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  omega

/-- A family of chain tops whose images are independent gives a lower bound on
the rank drop at the second power. -/
private theorem finrank_le_rank_gap_of_jordan_tops [FiniteDimensional K V]
    (B : Module.End K V) (tops : W →ₗ[K] V)
    (hind : Function.Injective (B.comp tops)) (hzero : B.comp (B.comp tops) = 0) :
    Module.finrank K W ≤ Module.finrank K B.range - Module.finrank K (B ^ 2).range := by
  rw [finrank_range_sub_finrank_range_sq]
  let bottoms : W →ₗ[K] ↥(B.range ⊓ B.ker) :=
    (B.comp tops).codRestrict _ fun w =>
      ⟨⟨tops w, rfl⟩, LinearMap.mem_ker.mpr (LinearMap.congr_fun hzero w)⟩
  exact bottoms.finrank_le_finrank_of_injective
    (fun _ _ h => hind (congrArg Subtype.val h))

/-- The prescribed two-copy block yields injective bottoms for length-two
Jordan chains at zero. -/
theorem jordan_tops_of_two_copy_block (B : Module.End K V) (j : W × W →ₗ[K] V)
    (hj : Function.Injective j) (d ε : K) (hd : d ≠ 0) (hε : ε * ε = 1)
    (hB : ∀ x y, B (j (x, y)) =
      j (d • (x + ε • y), -(d • (ε • x + y)))) :
    ∃ tops : W →ₗ[K] V,
      Function.Injective (B.comp tops) ∧ B.comp (B.comp tops) = 0 := by
  let tops := j.comp (LinearMap.inl K W W)
  have happ (x : W) : B (tops x) = j (d • x, -(d • (ε • x))) := by
    simpa [tops] using hB x 0
  refine ⟨tops, ?_, ?_⟩
  · intro x y hxy
    change B (tops x) = B (tops y) at hxy
    rw [happ, happ] at hxy
    exact (smul_right_injective W hd) (congrArg Prod.fst (hj hxy))
  · ext x
    change B (B (tops x)) = 0
    rw [happ, hB]
    have hcomm : ε * d * ε = d := by
      rw [mul_right_comm ε d ε, hε, one_mul]
    have hfirst : d • x + ε • -(d • (ε • x)) = 0 := by
      rw [smul_neg, smul_smul, smul_smul, hcomm, add_neg_cancel]
    have hsecond : ε • (d • x) + -(d • (ε • x)) = 0 := by
      rw [smul_smul, smul_smul, mul_comm ε d, add_neg_cancel]
    rw [hfirst, hsecond, smul_zero, neg_zero]
    exact j.map_zero

section Cayley

open scoped BigOperators

variable {G X : Type*} [Group G] [MulAction G X]

/-- The operator whose source row at `x` sums the values at `g • x` for `g ∈ C`. -/
def sourceRowActionSum (K : Type*) [Field K] (C : Finset G) : Module.End K (X → K) :=
  ∑ g ∈ C, LinearMap.funLeft K K (g • ·)

theorem sourceRowActionSum_apply (C : Finset G) (f : X → K) (x : X) :
    sourceRowActionSum K C f x = ∑ g ∈ C, f (g • x) := by
  simp [sourceRowActionSum, LinearMap.sum_apply, Finset.sum_apply]

end Cayley

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

theorem finrank_add_matrix_rank_sq_le
    {K n W : Type*} [Field K] [Fintype n] [AddCommGroup W] [Module K W]
    (A : Matrix n n K) (J : W →ₗ[K] (n → K))
    (hzero : ∀ w, A.mulVec (A.mulVec (J w)) = 0)
    (hinj : Function.Injective (fun w => A.mulVec (J w))) :
    Module.finrank K W + (A * A).rank ≤ A.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul]
  have h := finrank_le_rank_gap_of_jordan_tops A.mulVecLin J hinj (LinearMap.ext hzero)
  rw [pow_two, Module.End.mul_eq_comp] at h
  have hle : Module.finrank K (A.mulVecLin.comp A.mulVecLin).range ≤
      Module.finrank K A.mulVecLin.range :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

theorem zero_chain_family_through_injective_intertwiner
    {K E V W : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : E →ₗ[K] E) (S : V →ₗ[K] V) (L : E →ₗ[K] V) (J : W →ₗ[K] E)
    (hcomm : S.comp L = L.comp T) (hinj : Function.Injective L)
    (hzero : T.comp (T.comp J) = 0) (hbottom : Function.Injective (T.comp J)) :
    S.comp (S.comp (L.comp J)) = 0 ∧ Function.Injective (S.comp (L.comp J)) := by
  have h (x : E) : S (L x) = L (T x) := LinearMap.congr_fun hcomm x
  constructor
  · apply LinearMap.ext
    intro w
    change S (S (L (J w))) = 0
    have hzero_w : T (T (J w)) = 0 := LinearMap.congr_fun hzero w
    rw [h, h, hzero_w, map_zero]
  · intro x y hxy
    change S (L (J x)) = S (L (J y)) at hxy
    rw [h, h] at hxy
    exact hbottom (hinj hxy)

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
