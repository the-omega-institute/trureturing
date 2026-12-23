/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorMiss
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorMiss
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A common exterior miss for light points of a mutually missed set. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CoveredCommonMisses
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwelvePointTransversal

/-! A transversal count for the light points in a packing complement clique. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem common_exterior_miss (hv : Fintype.card V = 112)
    (B : Finset I) (W : I → Finset V) (nb : B.card = 106)
    (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (A : Finset V) (lo : 5 ≤ A.card) (hi : A.card ≤ 10)
    (miss : ∀ a ∈ A, ∀ b ∈ A, ¬ (packedGraph B W).Adj a b)
    (c : V) (hc : c ∈ A) (rc : (B.filter fun i => c ∈ W i).card = 10) :
    ∃ x ∉ A, ∀ a ∈ A, (B.filter fun i => a ∈ W i).card = 10 →
      ¬ (packedGraph B W).Adj x a := by
  classical
  let P (x : V) := B.filter fun i => x ∈ W i
  let U (x : V) := Finset.univ \ (packedGraph B W).neighborFinset x
  have mem (x y : V) : y ∈ U x ↔ ¬ (packedGraph B W).Adj x y := by
    simp [U]
  have degree (x : V) : (U x).card + 10 * (P x).card = 112 := by
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hv,
      SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree B W 11 hk hl]
    have b := Finset.card_le_univ ((packedGraph B W).neighborFinset x)
    rw [hv, SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree B W 11 hk hl] at b
    unfold P
    omega
  have sub (a : V) (ha : a ∈ A) : A ⊆ U a := fun b hb => (mem a b).mpr (miss a ha b hb)
  have nu : (U c).card = 12 := by
    change (P c).card = 10 at rc
    have := degree c
    omega
  have meet := light_point_transversal hv B W hk hl (U c) nu c (sub c hc hc) rc
    (fun z hz => (mem c z).mp hz)
  let H := A.biUnion P
  let X := U c \ A
  have nx : X.card = 12 - A.card := by
    unfold X
    rw [Finset.card_sdiff_of_subset (sub c hc), nu]
  have nh : H.card ≤ A.card * 10 := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _a ∈ A, 10 := by
        apply Finset.sum_le_sum
        intro a ha
        have low := Finset.card_le_card (sub a ha)
        have := degree a
        omega
      _ = _ := by simp
  let D (x : V) := P x \ H
  have cover : B ⊆ H ∪ X.biUnion D := by
    intro i hi'
    by_cases h : i ∈ H
    · exact Finset.mem_union_left _ h
    obtain ⟨x, hx⟩ := meet i hi'
    obtain ⟨xi, xu⟩ := Finset.mem_inter.mp hx
    have xp : i ∈ P x := Finset.mem_filter.mpr ⟨hi', xi⟩
    have xa : x ∉ A := fun ha => h (Finset.mem_biUnion.mpr ⟨x, ha, xp⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_sdiff.mpr ⟨xu, xa⟩, Finset.mem_sdiff.mpr ⟨xp, h⟩⟩)
  by_contra! bad
  have bound (x : V) (hx : x ∈ X) : (D x).card ≤ 12 - A.card := by
    have xa := (Finset.mem_sdiff.mp hx).2
    obtain ⟨a, ha, ra, edge⟩ := bad x xa
    let M := A ∩ U x
    have cap : M.card + (P x).card ≤ 12 := by
      by_cases small : (P x).card ≤ 10
      · have w := packedGraph_covered_misses_112 hv B W hk hl x a edge M
          (fun z hz => ⟨(mem x z).mp (Finset.mem_inter.mp hz).2,
            miss a ha z (Finset.mem_inter.mp hz).1⟩)
          (10 - (P x).card) 0 (by change (P x).card + _ = _; omega) (by simpa using ra)
        omega
      have inc : insert x M ⊆ U x := Finset.insert_subset
        ((mem x x).mpr (by simp)) Finset.inter_subset_right
      have le := Finset.card_le_card inc
      rw [Finset.card_insert_of_notMem (fun h => xa (Finset.mem_inter.mp h).1)] at le
      have := degree x
      unfold M
      omega
    have s : A ⊆ M ∪ (P x ∩ H).biUnion (fun i => W i ∩ A) := by
      intro z hz
      by_cases h : z ∈ U x
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h⟩)
      have adj := not_not.mp (mt (mem x z).mpr h)
      obtain ⟨i, ib, xi, zi⟩ := (packedGraph_adj_iff B W x z).mp adj
      have zw := Finset.mem_of_mem_erase zi
      have ih : i ∈ H := Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨ib, zw⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ib, xi⟩, ih⟩, Finset.mem_inter.mpr ⟨zw, hz⟩⟩)
    have count : A.card ≤ M.card + (P x ∩ H).card := by
      refine (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans ?_)
      apply Nat.add_le_add_left
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _i ∈ P x ∩ H, 1 := by
          apply Finset.sum_le_sum
          intro i hi'
          apply Finset.card_le_one.mpr
          intro u hu v hv'
          obtain ⟨ui, ua⟩ := Finset.mem_inter.mp hu
          obtain ⟨vi, va⟩ := Finset.mem_inter.mp hv'
          by_contra ne
          exact miss u ua v va ((packedGraph_adj_iff B W u v).mpr
            ⟨i, (Finset.mem_filter.mp (Finset.mem_inter.mp hi').1).1, ui,
              Finset.mem_erase.mpr ⟨Ne.symm ne, vi⟩⟩)
        _ = _ := by simp
    have eq := Finset.card_sdiff_add_card_inter (P x) H
    unfold D
    omega
  have total : B.card ≤ H.card + X.card * (12 - A.card) := by
    refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)
    apply Nat.add_le_add_left
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum bound).trans (by simp))
  rw [nx, nb] at total
  have cases : A.card = 5 ∨ A.card = 6 ∨ A.card = 7 ∨ A.card = 8 ∨
      A.card = 9 ∨ A.card = 10 := by omega
  rcases cases with h | h | h | h | h | h <;> rw [h] at total nh <;> omega

end CPECCBridge
