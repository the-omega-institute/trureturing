/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FullMissConcentration
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/FullMissConcentration
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Double intersections bound the number of outside points missed by full points. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwelvePointTransversal

/-! Concentration of uncovered pairs incident to points of replication eleven. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*} [DecidableEq V]

private theorem double_partner (B : Finset I) (W : I → Finset V)
    (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (U : Finset V) (c : V) (hc : c ∈ U)
    (rc : (B.filter fun i => c ∈ W i).card = 10)
    (miss : ∀ z ∈ U, ¬ (packedGraph B W).Adj c z)
    (i : I) (hi : i ∈ B) (two : (W i ∩ U).card = 2) :
    ∃ j ∈ B, c ∈ W j ∧ Disjoint (W i) (W j) := by
  classical
  have single (j : I) (hj : j ∈ B) (cj : c ∈ W j) (z : V) (hz : z ∈ W j ∩ U) :
      z = c := by
    obtain ⟨zj, zu⟩ := Finset.mem_inter.mp hz
    by_contra ne
    exact miss z zu ((packedGraph_adj_iff B W c z).mpr
      ⟨j, hj, cj, Finset.mem_erase.mpr ⟨ne, zj⟩⟩)
  have ci : c ∉ W i := by
    intro h
    have l : (W i ∩ U).card ≤ 1 := Finset.card_le_one.mpr
      fun z hz w hw => (single i hi h z hz).trans (single i hi h w hw).symm
    omega
  let P := B.filter fun j => c ∈ W j
  let F := fun z : V => P.filter fun j => z ∈ W j
  have lim (z : V) (hz : z ∈ W i \ U) : (F z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk'
    obtain ⟨jp, zj⟩ := Finset.mem_filter.mp hj
    obtain ⟨kp, zk⟩ := Finset.mem_filter.mp hk'
    obtain ⟨jb, cj⟩ := Finset.mem_filter.mp jp
    obtain ⟨kb, ck⟩ := Finset.mem_filter.mp kp
    by_contra ne
    exact (not_lt_of_ge (hl jb kb ne)) (Finset.one_lt_card.mpr
      ⟨c, Finset.mem_inter.mpr ⟨cj, ck⟩, z, Finset.mem_inter.mpr ⟨zj, zk⟩,
        fun e => (Finset.mem_sdiff.mp hz).2 (e ▸ hc)⟩)
  by_contra no
  have sub : P ⊆ (W i \ U).biUnion F := by
    intro j hj
    obtain ⟨jb, cj⟩ := Finset.mem_filter.mp hj
    have nd : ¬ Disjoint (W i) (W j) := fun d => no ⟨j, jb, cj, d⟩
    obtain ⟨z, zi, zj⟩ := Finset.not_disjoint_iff.mp nd
    have zu : z ∉ U := fun h => ci ((single j jb cj z (Finset.mem_inter.mpr ⟨zj, h⟩)) ▸ zi)
    exact Finset.mem_biUnion.mpr
      ⟨z, Finset.mem_sdiff.mpr ⟨zi, zu⟩, Finset.mem_filter.mpr ⟨hj, zj⟩⟩
  have le : P.card ≤ (W i \ U).card := by
    calc
      _ ≤ ((W i \ U).biUnion F).card := Finset.card_le_card sub
      _ ≤ ∑ z ∈ W i \ U, (F z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ W i \ U, 1 := Finset.sum_le_sum lim
      _ = _ := by simp
  have size := Finset.card_sdiff_add_card_inter (W i) U
  change P.card = 10 at rc
  rw [hk i hi, two] at size
  omega

variable [Fintype V]

private theorem full_miss_partner (hv : Fintype.card V = 112)
    (B : Finset I) (W : I → Finset V) (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (v w : V) (ne : v ≠ w) (miss : ¬ (packedGraph B W).Adj v w)
    (rv : (B.filter fun i => v ∈ W i).card = 11)
    (i : I) (hi : i ∈ B) (vi : v ∈ W i) (j : I) (hj : j ∈ B)
    (dis : Disjoint (W i) (W j)) : w ∈ W j := by
  classical
  let P := B.filter fun k => v ∈ W k
  let N := (packedGraph B W).neighborFinset v
  have size : N.card = (11 - 1) * 11 := by
    unfold N
    rw [SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree B W 11 hk hl v, rv]
  have eq : N = Finset.univ \ {v, w} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have edge : (packedGraph B W).Adj v x := by
        simpa only [N, SimpleGraph.mem_neighborFinset] using hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim edge.ne.symm (fun e => miss (e ▸ edge))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hv,
      Finset.card_pair ne, size]
  by_contra out
  have sub : W j ⊆ (P.erase i).biUnion (fun k => W j ∩ W k) := by
    intro x hx
    have xn : x ∈ N := by
      rw [eq]
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim (fun e => Finset.disjoint_left.mp dis vi (e ▸ hx))
        (fun e => out (e ▸ hx))
    obtain ⟨k, kb, vk, xk⟩ := (packedGraph_adj_iff B W v x).mp
      (by simpa only [N, SimpleGraph.mem_neighborFinset] using xn)
    have ki : k ≠ i := fun e => Finset.disjoint_left.mp dis
      (e ▸ Finset.mem_of_mem_erase xk) hx
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr
      ⟨ki, Finset.mem_filter.mpr ⟨kb, vk⟩⟩, Finset.mem_inter.mpr ⟨hx, Finset.mem_of_mem_erase xk⟩⟩
  have le : (W j).card ≤ (P.erase i).card := by
    calc
      _ ≤ ((P.erase i).biUnion fun k => W j ∩ W k).card := Finset.card_le_card sub
      _ ≤ ∑ k ∈ P.erase i, (W j ∩ W k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ P.erase i, 1 := by
        apply Finset.sum_le_sum
        intro k h
        obtain ⟨kb, vk⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase h)
        exact hl hj kb (fun e => Finset.disjoint_left.mp dis vi (e.symm ▸ vk))
      _ = _ := by simp
  have ip : i ∈ P := Finset.mem_filter.mpr ⟨hi, vi⟩
  change P.card = 11 at rv
  rw [hk j hj, Finset.card_erase_of_mem ip, rv] at le
  omega

theorem full_miss_concentration (hv : Fintype.card V = 112)
    (B : Finset I) (nb : B.card = 106) (W : I → Finset V)
    (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (U : Finset V) (nu : U.card = 12)
    (cap : ∀ i ∈ B, (W i ∩ U).card ≤ 2)
    (rep : ∀ v ∈ U, (B.filter fun i => v ∈ W i).card ≤ 10)
    (c d : V) (hc : c ∈ U) (hd : d ∈ U) (cd : c ≠ d)
    (rc : (B.filter fun i => c ∈ W i).card = 10)
    (rd : (B.filter fun i => d ∈ W i).card = 10)
    (mc : ∀ z ∈ U, ¬ (packedGraph B W).Adj c z)
    (md : ∀ z ∈ U, ¬ (packedGraph B W).Adj d z)
    (Z : Finset V) (out : ∀ w ∈ Z, w ∉ U)
    (wit : ∀ w ∈ Z, ∃ v : V, v ≠ w ∧ ¬ (packedGraph B W).Adj v w ∧
      (B.filter fun i => v ∈ W i).card = 11) :
    Z.card ≤ (B.filter fun i => (W i ∩ U).card = 2).card := by
  classical
  let D := B.filter fun i => (W i ∩ U).card = 2
  let F := fun i => Z.filter fun w => ∀ j ∈ B, Disjoint (W i) (W j) → w ∈ W j
  have sub : Z ⊆ D.biUnion F := by
    intro w hw
    obtain ⟨v, ne, miss, rv⟩ := wit w hw
    have vo : v ∉ U := by
      intro h
      have l := rep v h
      omega
    let e := fun x => 10 - (B.filter fun i => x ∈ W i).card
    have n := (transversal_incidence_counts hv B nb W hk hl U nu c hc rc mc cap e
      (fun x h => Nat.add_sub_of_le (rep x h))).2.2 v vo
      (U.filter fun x => ¬ (packedGraph B W).Adj v x) (fun x => Finset.mem_filter)
    have p : 0 < (D.filter fun i => v ∈ W i).card := by
      rw [rv] at n
      let M := U.filter fun x => ¬ (packedGraph B W).Adj v x
      have emp : M = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x h
        obtain ⟨xu, xn⟩ := Finset.mem_filter.mp h
        let N := (packedGraph B W).neighborFinset v
        have size : N.card = 110 := by
          unfold N
          rw [SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree B W 11 hk hl v, rv]
        have ns : N ⊆ Finset.univ \ {x, v, w} := by
          intro y hy
          have edge : (packedGraph B W).Adj v y := by
            simpa only [N, SimpleGraph.mem_neighborFinset] using hy
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact fun k => k.elim (fun a => xn (a ▸ edge))
            (fun a => a.elim edge.ne.symm (fun b => miss (b ▸ edge)))
        have notin : x ∉ ({v, w} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact fun k => k.elim (fun a => vo (a ▸ xu)) (fun b => out w hw (b ▸ xu))
        have t := Finset.card_le_card ns
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hv,
          Finset.card_insert_of_notMem notin, Finset.card_pair ne] at t
        omega
      change M.card + 11 + (D.filter fun i => v ∈ W i).card = 12 at n
      rw [emp, Finset.card_empty] at n
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp p
    obtain ⟨idb, vi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨i, idb, Finset.mem_filter.mpr ⟨hw,
      full_miss_partner hv B W hk hl v w ne miss rv i (Finset.mem_filter.mp idb).1 vi⟩⟩
  calc
    _ ≤ (D.biUnion F).card := Finset.card_le_card sub
    _ ≤ ∑ i ∈ D, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ D, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨ib, two⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, jb, cj, disj⟩ := double_partner B W hk hl U c hc rc mc i ib two
      obtain ⟨k, kb, dk, disk⟩ := double_partner B W hk hl U d hd rd md i ib two
      have jk : j ≠ k := fun h => mc d hd ((packedGraph_adj_iff B W c d).mpr
        ⟨j, jb, cj, Finset.mem_erase.mpr ⟨cd.symm, h.symm ▸ dk⟩⟩)
      have small : F i ⊆ W j ∩ W k := by
        intro w hw
        have f := (Finset.mem_filter.mp hw).2
        exact Finset.mem_inter.mpr ⟨f j jb disj, f k kb disk⟩
      exact (Finset.card_le_card small).trans (hl jb kb jk)
    _ = _ := by simp [D]

end CPECCBridge
