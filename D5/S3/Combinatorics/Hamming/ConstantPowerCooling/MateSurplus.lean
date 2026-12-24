/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/MateSurplus
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/MateSurplus
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A disjoint mate forces an exact incidence count for ten misses. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TenSetSurplus

/-! Counting intersections with the ten misses besides a mate in Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem mate_surplus (hv : Fintype.card V = 112)
    (C : Finset I) (W : I → Finset V) (hk : ∀ i ∈ C, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (T : Finset V) (ht : T.card = 10) (z q : V) (hz : z ∉ T)
    (miss : ∀ x ∈ T, ¬ (packedGraph C W).Adj x z)
    (cover : ∀ x : V, x ≠ z → x ≠ q → x ∉ T → (packedGraph C W).Adj x z)
    (deg : (C.filter fun i => z ∈ W i).card = 10)
    (mate : ∀ i ∈ C, q ∈ W i → ∃ j ∈ C, z ∈ W j ∧ Disjoint (W i) (W j))
    (a : V → ℕ) (rep : ∀ x ∈ T, (C.filter fun i => x ∈ W i).card + a x = 10) :
    C.card + (∑ i ∈ C, ((W i ∩ T).card - 1)) + (∑ x ∈ T, a x) = 110 ∧
    (104 ≤ C.card → (∑ i ∈ C, ((W i ∩ T).card - 1)) ≤ 2) := by
  classical
  let P := C.filter fun i => z ∈ W i
  have hit (i : I) (hi : i ∈ C) (zi : z ∉ W i) : 0 < (W i ∩ T).card := by
    by_contra! empty
    let J := P.filter fun j => ¬ Disjoint (W i) (W j)
    have sub : (W i).erase q ⊆ J.biUnion (fun j => W i ∩ W j) := by
      intro x hx
      obtain ⟨xq, xi⟩ := mem_erase.mp hx
      have xt : x ∉ T := fun h => (not_lt_of_ge empty)
        (card_pos.mpr ⟨x, mem_inter.mpr ⟨xi, h⟩⟩)
      have adj := cover x (fun e => zi (e ▸ xi)) xq xt
      obtain ⟨j, hj, xj, zj⟩ := (packedGraph_adj_iff C W x z).mp adj
      have jp : j ∈ P := mem_filter.mpr ⟨hj, mem_of_mem_erase zj⟩
      exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨jp, not_disjoint_iff.mpr ⟨x, xi, xj⟩⟩,
        mem_inter.mpr ⟨xi, xj⟩⟩
    have bound : ((W i).erase q).card ≤ J.card := by
      calc
        _ ≤ _ := card_le_card sub
        _ ≤ ∑ j ∈ J, (W i ∩ W j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ J, 1 := by
          apply sum_le_sum
          intro j hj
          obtain ⟨jc, zj⟩ := mem_filter.mp (mem_filter.mp hj).1
          exact hl hi jc (fun e => zi (e.symm ▸ zj))
        _ = _ := by simp
    have pc : P.card = 10 := deg
    by_cases qi : q ∈ W i
    · obtain ⟨j, hj, zj, dis⟩ := mate i hi qi
      have strict : J ⊂ P := ⟨filter_subset _ _, fun h =>
        (mem_filter.mp (h (mem_filter.mpr ⟨hj, zj⟩))).2 dis⟩
      have := card_lt_card strict
      rw [card_erase_of_mem qi, hk i hi] at bound
      omega
    · rw [erase_eq_of_notMem qi, hk i hi] at bound
      have := card_le_card (show J ⊆ P from filter_subset _ _)
      omega
  have splitCount (i : I) (hi : i ∈ C) :
      (W i ∩ T).card + (if z ∈ W i then 1 else 0) = (W i ∩ T).card - 1 + 1 := by
    split
    · next zi =>
        have zero : W i ∩ T = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨xi, xt⟩ := mem_inter.mp hx
          exact miss x xt ((packedGraph_adj_iff C W x z).mpr
            ⟨i, hi, xi, mem_erase.mpr ⟨fun e => hz (e.symm ▸ xt), zi⟩⟩)
        simp [zero]
    · next zi => have := hit i hi zi; omega
  have count := sum_congr (s₁ := C) rfl splitCount
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, deg] at count
  have inc : ∑ i ∈ C, (W i ∩ T).card = ∑ x ∈ T, (C.filter fun i => x ∈ W i).card := by
    calc
      _ = ∑ i ∈ C, ∑ x ∈ T, if x ∈ W i then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1
        ext x
        simp [and_comm]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have total := sum_congr (s₁ := T) rfl rep
  rw [sum_add_distrib, sum_const, ht, smul_eq_mul] at total
  constructor
  · omega
  · intro many
    by_contra! large
    have := ten_set_surplus hv C W hk hl T ht z hz miss a rep large
    omega

end CPECCBridge
