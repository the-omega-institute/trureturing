/- GID: D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts
   mirror-E: none(waiver:exact-combinatorial-bijection)
   anchors: []
   utility: none
   digest: Independent-set contraction counts yield balanced-pair correlation. -/

import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.Data.Set.Card

/-! Bases containing an independent set correspond to bases of its contraction. -/

namespace D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts

universe u

noncomputable def basisCount {α : Type u} (M : Matroid α) : ℕ :=
  {B : Set α | M.IsBase B}.ncard

noncomputable def containingCount {α : Type u} (M : Matroid α) (S : Set α) : ℕ :=
  {B : Set α | M.IsBase B ∧ S ⊆ B}.ncard

def Balanced {α : Type u} (M : Matroid α) : Prop :=
  ∀ N : Matroid α, N.IsMinor M →
    ∀ e ∈ N.E, ∀ f ∈ N.E, e ≠ f → N.Indep {e, f} →
      basisCount (N.contract {e, f}) * basisCount N ≤
        basisCount (N.contract {e}) * basisCount (N.contract {f})

/-- Removing the prescribed independent set and adjoining it back are inverse
maps between original containing bases and contraction bases. -/
theorem containing_count_eq_contraction {α : Type u} (M : Matroid α)
    {S : Set α} (hS : M.Indep S) :
    containingCount M S = basisCount (M.contract S) := by
  classical
  unfold containingCount basisCount
  apply Set.ncard_congr (fun B _ => B \ S)
  · intro B hB
    exact hS.contract_isBase_iff.mpr
      ⟨by simpa only [Set.sdiff_union_of_subset hB.2] using hB.1,
        Set.disjoint_sdiff_left⟩
  · intro B C hB hC hBC
    calc
      B = (B \ S) ∪ S := (Set.sdiff_union_of_subset hB.2).symm
      _ = (C \ S) ∪ S := congrArg (fun X : Set α => X ∪ S) hBC
      _ = C := Set.sdiff_union_of_subset hC.2
  · intro C hC
    obtain ⟨hbase, hdisj⟩ := hS.contract_isBase_iff.mp hC
    refine ⟨C ∪ S, ⟨hbase, Set.subset_union_right⟩, ?_⟩
    rw [Set.union_sdiff_right, hdisj.sdiff_eq_left]

private theorem containing_count_zero_of_not_indep {α : Type u}
    (M : Matroid α) {S : Set α} (hS : ¬ M.Indep S) :
    containingCount M S = 0 := by
  have hnone : {B : Set α | M.IsBase B ∧ S ⊆ B} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro B hB
    exact hS (hB.1.indep.subset hB.2)
  rw [containingCount, hnone, Set.ncard_empty]

/-- The minor-count balance condition implies the pairwise containing-base
inequality, including loops and dependent pairs. -/
theorem balanced_pairwise_negative_correlation {α : Type u} (M : Matroid α)
    (hM : Balanced M) (e : α) (he : e ∈ M.E) (f : α) (hf : f ∈ M.E)
    (hef : e ≠ f) :
    containingCount M {e, f} * containingCount M ∅ ≤
      containingCount M {e} * containingCount M {f} := by
  classical
  by_cases hpair : M.Indep {e, f}
  · have heI : M.Indep ({e} : Set α) := hpair.subset (by simp)
    have hfI : M.Indep ({f} : Set α) := hpair.subset (by simp)
    have hempty : containingCount M ∅ = basisCount M := by
      simp only [containingCount, basisCount, Set.empty_subset, and_true]
    have h := hM M Matroid.IsMinor.refl e he f hf hef hpair
    simpa only [containing_count_eq_contraction M hpair,
      containing_count_eq_contraction M heI,
      containing_count_eq_contraction M hfI, hempty] using h
  · rw [containing_count_zero_of_not_indep M hpair, zero_mul]
    exact Nat.zero_le _

end D5.S3.Combinatorics.Matroids.BasisMeasures.ContractionCounts
