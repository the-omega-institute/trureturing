/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/DiagonalNeighborhoods
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Diagonal Neighborhoods for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.BinomialConvolution

set_option autoImplicit false

open Finset ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {R A : Type*} [DecidableEq R]

/-- Each principal neighborhood contains its own coordinate and can be
substituted inside any neighborhood containing that coordinate. -/
structure Diagonal (N : R ⊕ A → Finset R) : Prop where
  self : ∀ i, i ∈ N (.inl i)
  closed : ∀ l i, i ∈ N l → N (.inl i) ⊆ N l

def withFillers {L : Type*} (N : L → Finset R) : R ⊕ L → Finset R :=
  Sum.elim singleton N

def merge (d : R → ℕ) (q : R ⊕ A → ℕ) : R ⊕ A → ℕ :=
  Sum.elim (fun i => d i + q (.inl i)) (fun j => q (.inr j))

omit [DecidableEq R] in
private theorem merge_sum (d : R → ℕ) (q : R ⊕ A → ℕ) (B : Finset (R ⊕ A)) :
    (∑ l ∈ B, merge d q l) = (∑ i ∈ B.toLeft, d i) + ∑ l ∈ B, q l := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := B), sum_disjSum]
  conv_rhs => rw [show ∑ l ∈ B, q l = _ from sum_sum_eq_sum_toLeft_add_sum_toRight _ _]
  simp only [merge, Sum.elim_inl, Sum.elim_inr, sum_add_distrib, add_assoc]

theorem filler_union {L : Type*} (N : L → Finset R) (F : Finset R) (B : Finset L) :
    (F.disjSum B).biUnion (withFillers N) = F ∪ B.biUnion N := by
  ext x
  simp [withFillers, mem_biUnion, Sum.exists]

/-- Splitting a principal demand between its diagonal singleton and its full row
preserves Hall feasibility for every split with singleton demand at most one. -/
theorem hall_split (N : R ⊕ A → Finset R) (hN : Diagonal N)
    (d : R → ℕ) (hd : ∀ i, d i ≤ 1) (q : R ⊕ A → ℕ) :
    DemandHall N (merge d q) ↔ DemandHall (withFillers N) (Sum.elim d q) := by
  classical
  constructor
  · intro h J
    let F := J.toLeft
    let B := J.toRight
    let U := B.biUnion N
    let K := B ∪ (F ∩ U).map Function.Embedding.inl
    have hKU : K.biUnion N = U := by
      ext x
      constructor
      · intro hx
        obtain ⟨l, hl, hxl⟩ := mem_biUnion.mp hx
        rcases mem_union.mp hl with hl | hl
        · exact mem_biUnion.mpr ⟨l, hl, hxl⟩
        · obtain ⟨i, hi, rfl⟩ := mem_map.mp hl
          obtain ⟨l, hl, hil⟩ := mem_biUnion.mp (mem_inter.mp hi).2
          exact mem_biUnion.mpr ⟨l, hl, hN.closed l i hil hxl⟩
      · intro hx
        obtain ⟨l, hl, hxl⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨l, mem_union_left _ hl, hxl⟩
    have hB : B ⊆ K := subset_union_left
    have hF : F ∩ U ⊆ K.toLeft := by
      intro i hi
      exact mem_toLeft.mpr (mem_union_right _ (mem_map_of_mem _ hi))
    have h1 : (∑ i ∈ F ∩ U, d i) + (∑ l ∈ B, q l) ≤ U.card := by
      have hk := h K
      rw [merge_sum, hKU] at hk
      exact (Nat.add_le_add (sum_le_sum_of_subset hF) (sum_le_sum_of_subset hB)).trans hk
    have h2 : (∑ i ∈ F \ U, d i) ≤ (F \ U).card := by
      simpa using sum_le_sum (s := F \ U) (fun i _ => hd i)
    have hsum : (∑ i ∈ F \ U, d i) + ∑ i ∈ F ∩ U, d i = ∑ i ∈ F, d i := by
      rw [← sum_union (by grind only [disjoint_left, mem_sdiff, mem_inter] :
        Disjoint (F \ U) (F ∩ U)), sdiff_union_inter]
    have hcard : (F ∪ U).card = U.card + (F \ U).card := by
      have hu := card_union_add_card_inter F U
      have h := card_sdiff_add_card_inter F U
      omega
    have hJ : J = F.disjSum B := toLeft_disjSum_toRight.symm
    rw [hJ, sum_sumElim, filler_union, hcard, ← hsum]
    omega
  · intro h B
    have hs := h (B.toLeft.disjSum B)
    rw [sum_sumElim, filler_union] at hs
    have hsub : B.toLeft ⊆ B.biUnion N := fun i hi =>
      mem_biUnion.mpr ⟨.inl i, mem_toLeft.mp hi, hN.self i⟩
    rwa [union_eq_right.mpr hsub, ← merge_sum] at hs

end ThawinrakRegroup
