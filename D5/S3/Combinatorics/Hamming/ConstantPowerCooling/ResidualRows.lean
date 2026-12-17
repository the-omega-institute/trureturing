/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualRows
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualRows
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Full point witnesses force all rows to meet the residual block. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Row coverage from full point witnesses in a linear packing. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem residual_rows_meet (hv : Fintype.card V = 112)
    (B : Finset I) (W : I → Finset V) (hk : ∀ i ∈ B, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ B → j ∈ B → i ≠ j → (W i ∩ W j).card ≤ 1)
    (b f : I) (hb : b ∈ B) (hf : f ∈ B)
    (R : Finset I) (sub : R ⊆ B) (nr : R.card ≤ 8)
    (T : Finset V) (nt : 8 ≤ T.card) (tb : T ⊆ W b) (tf : Disjoint T (W f))
    (witness : ∀ t ∈ T, ∃ i ∈ R, ∃ x ∈ W i, x ≠ t ∧
      ¬ (packedGraph B W).Adj x t ∧ (B.filter fun k => x ∈ W k).card = 11)
    (partner : ∀ d ∈ R, Disjoint (W d) (W f) → ∀ i ∈ R,
      (W i ∩ W f).Nonempty → ∃ j ∈ B, j ≠ b ∧ Disjoint (W i) (W j)) :
    ∀ i ∈ R, (W i ∩ W f).Nonempty := by
  classical
  have force (i : I) (hi : i ∈ B) (t x : V) (xi : x ∈ W i) (ne : x ≠ t)
      (miss : ¬ (packedGraph B W).Adj x t) (full : (B.filter fun k => x ∈ W k).card = 11)
      (j : I) (hj : j ∈ B) (dis : Disjoint (W i) (W j)) : t ∈ W j := by
    let P := B.filter fun k => x ∈ W k
    let N := (packedGraph B W).neighborFinset x
    have eq : N = Finset.univ \ {x, t} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        have adj : (packedGraph B W).Adj x z := by
          simpa only [N, SimpleGraph.mem_neighborFinset] using hz
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨trivial, fun h => h.elim adj.ne.symm (fun e => miss (e ▸ adj))⟩
      unfold N
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hv,
        Finset.card_pair ne, SimpleGraph.card_neighborFinset_eq_degree,
        packedGraph_degree B W 11 hk hl x, full]
    by_contra out
    have cover : W j ⊆ (P.erase i).biUnion (fun k => W j ∩ W k) := by
      intro z hz
      have zn : z ∈ N := by
        rw [eq]
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h => h.elim (fun e => Finset.disjoint_left.mp dis xi (e ▸ hz))
          (fun e => out (e ▸ hz))
      obtain ⟨k, kb, xk, zk⟩ := (packedGraph_adj_iff B W x z).mp
        (by simpa only [N, SimpleGraph.mem_neighborFinset] using zn)
      have ki : k ≠ i := fun e => Finset.disjoint_left.mp dis
        (e ▸ Finset.mem_of_mem_erase zk) hz
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr
        ⟨ki, Finset.mem_filter.mpr ⟨kb, xk⟩⟩, Finset.mem_inter.mpr ⟨hz, Finset.mem_of_mem_erase zk⟩⟩
    have lim : (W j).card ≤ (P.erase i).card := by
      refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
      calc
        _ ≤ ∑ _k ∈ P.erase i, 1 := by
          apply Finset.sum_le_sum
          intro k h
          obtain ⟨kb, xk⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase h)
          exact hl hj kb (fun e => Finset.disjoint_left.mp dis xi (e.symm ▸ xk))
        _ = _ := by simp
    have ip : i ∈ P := Finset.mem_filter.mpr ⟨hi, xi⟩
    change P.card = 11 at full
    rw [hk j hj, Finset.card_erase_of_mem ip, full] at lim
    omega
  intro d hd
  by_contra empty
  have df : Disjoint (W d) (W f) := Finset.disjoint_left.mpr fun x hx hy =>
    empty ⟨x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
  let S := R.filter fun i => (W i ∩ W f).Nonempty
  have small : S ⊆ R.erase d := by
    intro i hi
    obtain ⟨ir, hit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun e => empty (e ▸ hit), ir⟩
  let A (i : I) := T.filter fun t => ∃ x ∈ W i, x ≠ t ∧
    ¬ (packedGraph B W).Adj x t ∧ (B.filter fun k => x ∈ W k).card = 11
  have cover : T ⊆ S.biUnion A := by
    intro t ht
    obtain ⟨i, ir, x, xi, ne, miss, full⟩ := witness t ht
    have hit : (W i ∩ W f).Nonempty := by
      by_contra no
      have dis : Disjoint (W i) (W f) := Finset.disjoint_left.mpr fun z hz hy =>
        no ⟨z, Finset.mem_inter.mpr ⟨hz, hy⟩⟩
      exact Finset.disjoint_left.mp tf ht (force i (sub ir) t x xi ne miss full f hf dis)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨ir, hit⟩,
      Finset.mem_filter.mpr ⟨ht, x, xi, ne, miss, full⟩⟩
  have lim : T.card ≤ S.card := by
    refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _i ∈ S, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨ir, hit⟩ := Finset.mem_filter.mp hi
        obtain ⟨j, hj, jb, dis⟩ := partner d hd df i ir hit
        apply le_trans _ (hl hj hb jb)
        apply Finset.card_le_card
        intro t ht
        obtain ⟨tt, x, xi, ne, miss, full⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_inter.mpr ⟨force i (sub ir) t x xi ne miss full j hj dis, tb tt⟩
      _ = _ := by simp
  have bound := Finset.card_le_card small
  rw [Finset.card_erase_of_mem hd] at bound
  omega

end CPECCBridge
