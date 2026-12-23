/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairSurplus
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/PairSurplus
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A covered pair forces surplus in block intersections with a missed set. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CoveredCommonMisses

/-! Intersection surplus for the involution obstruction of Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem covered_pair_surplus (hv : Fintype.card V = 112)
    (C : Finset I) (W : I → Finset V) (hk : ∀ i ∈ C, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (T : Finset V) (x y z : V) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∉ T)
    (hxy : (packedGraph C W).Adj x y)
    (hxz : ¬ (packedGraph C W).Adj x z) (hyz : ¬ (packedGraph C W).Adj y z)
    (a b : ℕ) (ha : (C.filter fun i => x ∈ W i).card + a = 10)
    (hb : (C.filter fun i => y ∈ W i).card + b = 10) :
    T.card ≤ 2 + a + b + a * b + ∑ i ∈ C, ((W i ∩ T).card - 1) := by
  classical
  -- Give x priority so the block containing both endpoints pays for y.
  let P := fun i => if x ∈ W i then (W i ∩ T).erase x
    else if y ∈ W i then (W i ∩ T).erase y else ∅
  let S := C.biUnion P
  have cost : S.card ≤ ∑ i ∈ C, ((W i ∩ T).card - 1) := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    unfold P
    split
    · next h => exact le_of_eq (card_erase_of_mem (mem_inter.mpr ⟨h, hx⟩))
    · split
      · next h => exact le_of_eq (card_erase_of_mem (mem_inter.mpr ⟨h, hy⟩))
      · exact Nat.zero_le _
  have ys : y ∈ S := by
    obtain ⟨i, hi, xi, yi⟩ := (packedGraph_adj_iff C W x y).mp hxy
    refine mem_biUnion.mpr ⟨i, hi, ?_⟩
    simp only [P, ite_eq_left xi]
    exact mem_erase.mpr ⟨hxy.ne.symm, mem_inter.mpr ⟨mem_of_mem_erase yi, hy⟩⟩
  let U := T \ insert x S
  have miss : ∀ w ∈ insert z U, ¬ (packedGraph C W).Adj x w ∧
      ¬ (packedGraph C W).Adj y w := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨hxz, hyz⟩
    obtain ⟨wt, out⟩ := mem_sdiff.mp hw
    have wx : w ≠ x := fun e => out (mem_insert.mpr (.inl e))
    have ws : w ∉ S := fun h => out (mem_insert_of_mem h)
    have wy : w ≠ y := fun e => ws (e.symm ▸ ys)
    have avoid (i : I) (hi : i ∈ C) (wi : w ∈ W i) (h : x ∈ W i ∨ y ∈ W i) : False := by
      apply ws
      refine mem_biUnion.mpr ⟨i, hi, ?_⟩
      by_cases xi : x ∈ W i
      · simp only [P, ite_eq_left xi]
        exact mem_erase.mpr ⟨wx, mem_inter.mpr ⟨wi, wt⟩⟩
      · simp only [P, ite_eq_right xi, ite_eq_left (h.resolve_left xi)]
        exact mem_erase.mpr ⟨wy, mem_inter.mpr ⟨wi, wt⟩⟩
    constructor
    · intro e
      obtain ⟨i, hi, xi, wi⟩ := (packedGraph_adj_iff C W x w).mp e
      exact avoid i hi (mem_of_mem_erase wi) (.inl xi)
    · intro e
      obtain ⟨i, hi, yi, wi⟩ := (packedGraph_adj_iff C W y w).mp e
      exact avoid i hi (mem_of_mem_erase wi) (.inr yi)
  have bound := packedGraph_covered_misses_112 hv C W hk hl x y hxy _ miss a b ha hb
  rw [card_insert_of_notMem (show z ∉ U from fun h => hz (mem_sdiff.mp h).1)] at bound
  have cover : T.card ≤ U.card + (insert x S).card := by
    have sub : T ⊆ U ∪ insert x S := by
      intro w hw
      by_cases h : w ∈ insert x S
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, h⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have := card_insert_le x S
  omega

end CPECCBridge
