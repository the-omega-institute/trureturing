/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A light point forces a twelve-point transversal and exact incidence counts. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Counting block intersections with a saturated twelve-point set. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem light_point_transversal (hv : Fintype.card V = 112)
    (B : Finset I) (W : I → Finset V) (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (U : Finset V) (nu : U.card = 12) (c : V) (hc : c ∈ U)
    (rc : (B.filter fun i => c ∈ W i).card = 10)
    (miss : ∀ z ∈ U, ¬ (packedGraph B W).Adj c z) :
    ∀ i ∈ B, (W i ∩ U).Nonempty := by
  classical
  let P := B.filter fun i => c ∈ W i
  let N := (packedGraph B W).neighborFinset c
  have ns : N ⊆ Finset.univ \ U := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      miss z h (by simpa only [N, SimpleGraph.mem_neighborFinset] using hz)⟩
  have eq : N = Finset.univ \ U := by
    apply Finset.eq_of_subset_of_card_le ns
    have n : N.card = (11 - 1) * P.card :=
      (SimpleGraph.card_neighborFinset_eq_degree _ _).trans (packedGraph_degree B W 11 hk hl c)
    change P.card = 10 at rc
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hv, nu]
    omega
  intro i hi
  by_contra empty
  have sub : W i ⊆ P.biUnion (fun j => W i ∩ W j) := by
    intro z hz
    have zn : z ∈ N := by
      rw [eq]
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h => empty ⟨z, Finset.mem_inter.mpr ⟨hz, h⟩⟩⟩
    obtain ⟨j, hj, cj, zj⟩ := (packedGraph_adj_iff B W c z).mp
      (by simpa only [N, SimpleGraph.mem_neighborFinset] using zn)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, cj⟩,
      Finset.mem_inter.mpr ⟨hz, Finset.mem_of_mem_erase zj⟩⟩
  have bound : (W i).card ≤ 10 := by
    calc
      _ ≤ (P.biUnion fun j => W i ∩ W j).card := Finset.card_le_card sub
      _ ≤ ∑ j ∈ P, (W i ∩ W j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ P, 1 := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨jb, cj⟩ := Finset.mem_filter.mp hj
        exact hl hi jb (fun e => empty ⟨c, Finset.mem_inter.mpr ⟨e.symm ▸ cj, hc⟩⟩)
      _ = 10 := by simp [P, rc]
  rw [hk i hi] at bound
  omega

omit [Fintype V] in
private theorem one_or_two_sum (B : Finset I) (W : I → Finset V) (U : Finset V)
    (hit : ∀ i ∈ B, (W i ∩ U).Nonempty)
    (cap : ∀ i ∈ B, (W i ∩ U).card ≤ 2) :
    ∑ i ∈ B, (W i ∩ U).card =
      B.card + (B.filter fun i => (W i ∩ U).card = 2).card := by
  have eq : ∑ i ∈ B, (W i ∩ U).card =
      ∑ i ∈ B, (1 + if (W i ∩ U).card = 2 then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have l := Finset.card_pos.mpr (hit i hi)
    have u := cap i hi
    split <;> omega
  rw [eq, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp

theorem transversal_incidence_counts (hv : Fintype.card V = 112)
    (B : Finset I) (nb : B.card = 106) (W : I → Finset V)
    (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (U : Finset V) (nu : U.card = 12) (c : V) (hc : c ∈ U)
    (rc : (B.filter fun i => c ∈ W i).card = 10)
    (miss : ∀ z ∈ U, ¬ (packedGraph B W).Adj c z)
    (cap : ∀ i ∈ B, (W i ∩ U).card ≤ 2)
    (e : V → ℕ) (rep : ∀ z ∈ U, (B.filter fun i => z ∈ W i).card + e z = 10) :
    let D := B.filter fun i => (W i ∩ U).card = 2
    (B.filter fun i => (W i ∩ U).card = 1).card + D.card = 106 ∧
    (∑ z ∈ U, e z) + D.card = 14 ∧
    ∀ z ∉ U, ∀ M : Finset V,
      (∀ v, v ∈ M ↔ v ∈ U ∧ ¬ (packedGraph B W).Adj z v) →
      M.card + (B.filter fun i => z ∈ W i).card + (D.filter fun i => z ∈ W i).card = 12 := by
  classical
  let D := B.filter fun i => (W i ∩ U).card = 2
  have hit := light_point_transversal hv B W hk hl U nu c hc rc miss
  refine ⟨?_, ?_, ?_⟩
  · have eq : (B.filter fun i => (W i ∩ U).card ≠ 2) =
        (B.filter fun i => (W i ∩ U).card = 1) := by
      ext i
      simp only [Finset.mem_filter]
      by_cases h : i ∈ B
      · have l := Finset.card_pos.mpr (hit i h)
        have u := cap i h
        simp only [h, true_and, ne_eq]
        omega
      simp [h]
    have n := Finset.card_filter_add_card_filter_not (s := B) (fun i => (W i ∩ U).card = 2)
    rw [eq, nb] at n
    exact (Nat.add_comm _ _).trans n
  · have double : ∑ i ∈ B, (W i ∩ U).card = ∑ z ∈ U, (B.filter fun i => z ∈ W i).card := by
      calc
        _ = ∑ i ∈ B, ∑ z ∈ U, if z ∈ W i then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          have f : (U.filter fun z => z ∈ W i) = W i ∩ U := by
            ext z
            simp [and_comm]
          simp [f]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          rw [← Finset.sum_filter]
          simp
    have tot := Finset.sum_congr (s₁ := U) (s₂ := U) rfl rep
    rw [Finset.sum_add_distrib, ← double, one_or_two_sum B W U hit cap,
      nb, Finset.sum_const, smul_eq_mul, nu] at tot
    omega
  intro z hz M hm
  let P := B.filter fun i => z ∈ W i
  let A := P.biUnion fun i => W i ∩ U
  have pair : (↑P : Set I).PairwiseDisjoint (fun i => W i ∩ U) := by
    intro i hi j hj ne
    obtain ⟨ib, zi⟩ := Finset.mem_filter.mp hi
    obtain ⟨jb, zj⟩ := Finset.mem_filter.mp hj
    apply Finset.disjoint_left.mpr
    intro v vi vj
    obtain ⟨wi, vu⟩ := Finset.mem_inter.mp vi
    exact (not_lt_of_ge (hl ib jb ne)) (Finset.one_lt_card.mpr
      ⟨z, Finset.mem_inter.mpr ⟨zi, zj⟩, v, Finset.mem_inter.mpr ⟨wi, (Finset.mem_inter.mp vj).1⟩,
        fun h => hz (h.symm ▸ vu)⟩)
  have mem (v : V) : v ∈ A ↔ v ∈ U ∧ (packedGraph B W).Adj z v := by
    constructor
    · intro h
      obtain ⟨i, hi, k⟩ := Finset.mem_biUnion.mp h
      obtain ⟨ib, zi⟩ := Finset.mem_filter.mp hi
      obtain ⟨vi, vu⟩ := Finset.mem_inter.mp k
      exact ⟨vu, (packedGraph_adj_iff B W z v).mpr
        ⟨i, ib, zi, Finset.mem_erase.mpr ⟨fun e => hz (e ▸ vu), vi⟩⟩⟩
    rintro ⟨vu, adj⟩
    obtain ⟨i, ib, zi, vi⟩ := (packedGraph_adj_iff B W z v).mp adj
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨ib, zi⟩,
      Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase vi, vu⟩⟩
  have dis : Disjoint M A := Finset.disjoint_left.mpr fun v h k => ((hm v).mp h).2 ((mem v).mp k).2
  have un : M ∪ A = U := by
    ext v
    rw [Finset.mem_union, hm, mem]
    tauto
  have count := Finset.card_union_of_disjoint dis
  rw [un, nu] at count
  have sw : (P.filter fun i => (W i ∩ U).card = 2) = D.filter fun i => z ∈ W i := by
    ext i
    simp only [P, D, Finset.mem_filter]
    tauto
  have size : A.card = ∑ i ∈ P, (W i ∩ U).card := Finset.card_biUnion pair
  rw [one_or_two_sum P W U (fun i h => hit i (Finset.mem_filter.mp h).1)
    (fun i h => cap i (Finset.mem_filter.mp h).1), sw] at size
  change M.card + P.card + (D.filter fun i => z ∈ W i).card = 12
  omega

end CPECCBridge
