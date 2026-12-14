/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: High-degree forcing for an octagon with at least nine odd pendant leaves. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open SimpleGraph Finset
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

private theorem no_crossingPath_of_pendant_avoidance {G : SimpleGraph V} {v : V} {k : ℕ}
    (hv : k + 4 ≤ count G v univ) (hr : ¬ Seven.octagonPendant k ⊑ G) :
    ¬ CrossingPath G (neighborsIn Gᶜ v univ) (neighborsIn G v univ) := by
  let A := neighborsIn Gᶜ v univ
  let B := neighborsIn G v univ
  rintro ⟨a, b, ha, hb, hpath⟩
  have hAB : Disjoint A B := (neighbors_disjoint G v univ).symm
  let e : Fin 7 ≃ Fin 4 ⊕ Fin 3 :=
    Equiv.ofBijective (![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1,
      Sum.inl 2, Sum.inr 2, Sum.inl 3]) (by decide)
  let p : Fin 7 ↪ V :=
    e.toEmbedding.trans ⟨Sum.elim b a, Sum.elim_injective.mpr ⟨b.injective, a.injective,
      fun i j h => disjoint_left.mp hAB (ha j) (h ▸ hb i)⟩⟩
  have hpr : Set.range p = Set.range b ∪ Set.range a := by
    rw [show Set.range p = Set.range (Sum.elim b a) from e.surjective.range_comp _]
    ext x
    constructor
    · rintro ⟨i | j, rfl⟩
      exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨j, rfl⟩]
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr j, rfl⟩]
  have hpv : v ∉ Set.range p := by
    rw [hpr]
    rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · have : v ∈ B := hi ▸ hb i
      exact G.irrefl (mem_neighborsIn.mp this).2
    · have : v ∈ A := hj ▸ ha j
      exact Gᶜ.irrefl (mem_neighborsIn.mp this).2
  apply hr
  refine Seven.copy_of_seven_path p hpv (fun i => ?_) (mem_neighborsIn.mp (hb 0)).2
    (mem_neighborsIn.mp (hb 3)).2 ?_
  · fin_cases i
    exacts [(hpath 0).1, (hpath 0).2, (hpath 1).1, (hpath 1).2, (hpath 2).1, (hpath 2).2]
  · have hsubset : (↑B : Set V) \ Set.range b ⊆ G.neighborSet v \ Set.range p := by
      rw [hpr]
      rintro x ⟨hx, hnb⟩
      exact ⟨(mem_neighborsIn.mp hx).2, fun h => h.elim hnb
        (fun ⟨j, hj⟩ => disjoint_left.mp hAB (hj ▸ ha j) hx)⟩
    have hle := Set.ncard_le_ncard hsubset
    rw [Set.ncard_sdiff (Set.range_subset_iff.mpr hb), Set.ncard_coe_finset,
      Set.ncard_range_of_injective b.injective, Nat.card_fin] at hle
    change B.card - 4 ≤ _ at hle
    change k + 4 ≤ B.card at hv
    omega

private theorem no_pathSeven_in_red_neighbors {G : SimpleGraph V} {v : V} {k : ℕ}
    (hv : k + 7 ≤ count G v univ) (hr : ¬ Seven.octagonPendant k ⊑ G) :
    ¬ pathGraph 7 ⊑ G.induce (↑(neighborsIn G v univ) : Set V) := by
  rintro ⟨f⟩
  let p : Fin 7 ↪ V := ⟨fun i => (f i).val, fun _ _ h => f.injective (Subtype.ext h)⟩
  have hAdj (i : Fin 7) : G.Adj v (p i) := (mem_neighborsIn.mp (f i).property).2
  have hv' : v ∉ Set.range p := by
    rintro ⟨i, hi⟩
    exact (hAdj i).ne hi.symm
  have hpSubset : Set.range p ⊆ G.neighborSet v := Set.range_subset_iff.mpr hAdj
  apply hr
  refine Seven.copy_of_seven_path p hv' (fun i => ?_) (hAdj 0) (hAdj 6) ?_
  · exact f.toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl))
  · rw [Set.ncard_sdiff hpSubset, Set.ncard_range_of_injective p.injective, Nat.card_fin,
      ← count_univ]
    omega

private theorem count_partition_with_center {G : SimpleGraph V} {v x : V}
    (hx : x ∈ neighborsIn G v univ) :
    count G x univ = count G x (neighborsIn G v univ) +
      count G x (neighborsIn Gᶜ v univ) + 1 := by
  have hd := neighbors_disjoint G v univ
  have h := count_union G x hd
  rw [neighbors_partition] at h
  have he : Disjoint (univ.erase v : Finset V) {v} :=
    disjoint_singleton_right.mpr (notMem_erase v univ)
  have hu : (univ.erase v : Finset V) ∪ {v} = univ := by simp
  have ht := count_union G x he
  rw [hu, h] at ht
  have hv : count G x {v} = 1 := by
    unfold count neighborsIn
    rw [filter_true_of_mem (fun y hy => by
      obtain rfl := mem_singleton.mp hy
      exact (mem_neighborsIn.mp hx).2.symm), card_singleton]
  rwa [hv] at ht

private theorem high_degree_sum_lt {k a d e t : ℕ} (hk : 9 ≤ k) (ho : Odd k)
    (hd : k + 7 ≤ d) (hcard : a + d = 2 * k + 6)
    (he : e ≤ 5 * d) (hes : d = 16 → e ≤ 76)
    (ht : 2 ≤ a → t + 6 ≤ 3 * a + 2 * d) (ht₀ : a ≤ 1 → t ≤ d) :
    d + e + t < ((if k = 9 then 8 else 10) + 1) * d := by
  by_cases h : k = 9
  · subst k
    change d + e + t < 9 * d
    by_cases ha : 2 ≤ a
    · have ht' := ht ha
      by_cases h16 : d = 16
      · have := hes h16
        omega
      · omega
    · have := ht₀ (by omega)
      omega
  · obtain ⟨j, hj⟩ := ho
    rw [ite_eq_right h]
    by_cases ha : 2 ≤ a
    · have := ht ha
      omega
    · have := ht₀ (by omega)
      omega

/-- In a host of order `2*k+7`, a vertex of degree at least `k+7` forces the
octagon with `k` pendant leaves in one of the two colors. -/
theorem copy_of_high_degree_odd_octagon {G : SimpleGraph V} {v : V} {k : ℕ}
    (hk : 9 ≤ k) (ho : Odd k) (horder : Fintype.card V = 2 * k + 7)
    (hv : k + 7 ≤ count G v univ) :
    Seven.octagonPendant k ⊑ G ∨ Seven.octagonPendant k ⊑ Gᶜ := by
  classical
  by_cases hred : Seven.octagonPendant k ⊑ G
  · exact Or.inl hred
  right
  let A := neighborsIn Gᶜ v univ
  let B := neighborsIn G v univ
  have hcard := degree_sum_compl G v
  change B.card + A.card + 1 = Fintype.card V at hcard
  have hd : k + 7 ≤ B.card := hv
  have hp := no_pathSeven_in_red_neighbors hv hred
  have hinternal := sum_count_add_mod_six_le_of_no_pathSeven hp
  change (∑ x ∈ B, count G x B) + B.card % 6 ≤ 5 * B.card at hinternal
  have hcross (ha : 2 ≤ A.card) : crossingEdges G A B + 6 ≤ 3 * A.card + 2 * B.card :=
    crossingEdges_add_six_le_of_no_path ha (by omega) (no_crossingPath_of_pendant_avoidance (by omega) hred)
  have hcross₀ (ha : A.card ≤ 1) : crossingEdges G A B ≤ B.card := by
    change (∑ x ∈ A, count G x B) ≤ B.card
    exact (sum_count_le G fun x _ => count_le_card G x B).trans
      (by simpa using Nat.mul_le_mul_right B.card ha)
  let r := if k = 9 then 8 else 10
  have hsum : (∑ x ∈ B, count G x univ) < (r + 1) * B.card := by
    have h := sum_congr (s₁ := B) rfl (fun _ hx => count_partition_with_center (G := G) (v := v) hx)
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← count_comm G A B] at h
    change (∑ x ∈ B, count G x univ) =
      (∑ x ∈ B, count G x B) + crossingEdges G A B + B.card at h
    rw [h, Nat.add_comm _ B.card, ← Nat.add_assoc]
    exact high_degree_sum_lt hk ho hd (by omega) (by omega) (fun h => by rw [h] at hinternal; omega)
      hcross hcross₀
  obtain ⟨x, hxb, hr⟩ : ∃ x ∈ B, count G x univ ≤ r := by
    by_contra! h
    have hlarge : B.card * (r + 1) ≤ ∑ x ∈ B, count G x univ := by
      simpa using (sum_le_sum (g := fun x => count G x univ)
        (f := fun _ => r + 1) (s := B) (fun x hx => by have := h x hx; omega))
    rw [Nat.mul_comm] at hlarge
    omega
  have hpart := count_across_partition (G := Gᶜ) (v := v) (b := x) (by rw [compl_compl]; exact hxb)
  rw [compl_compl] at hpart
  change count Gᶜ x univ = count Gᶜ x A + count Gᶜ x B at hpart
  have hcount := count_le_card Gᶜ x A
  have hdeg := degree_sum_compl G x
  have hr' : count G x univ ≤ k - 1 ∧ 8 ≤ count Gᶜ x B := by
    obtain ⟨j, hj⟩ := ho
    unfold r at hr
    split at hr <;> omega
  obtain ⟨c, hc, _, hcyc⟩ := blue_octagon_through_of_no_red_pathSeven (by omega) hxb hr'.2 hp
  have hfull : k + 7 ≤ count Gᶜ x univ := by omega
  have hmeet : (Gᶜ.neighborSet x ∩ Set.range c).ncard ≤ 7 := by
    have hsub : Gᶜ.neighborSet x ∩ Set.range c ⊆ Set.range c \ {x} :=
      fun y hy => ⟨hy.2, fun he => Gᶜ.irrefl (he ▸ hy.1)⟩
    have h := Set.ncard_le_ncard hsub
    have hxrange : ({x} : Set V) ⊆ Set.range c := Set.singleton_subset_iff.mpr ⟨0, hc⟩
    rw [Set.ncard_sdiff hxrange,
      Set.ncard_range_of_injective c.injective, Nat.card_fin, Set.ncard_singleton] at h
    exact h
  have hsum' := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Gᶜ.neighborSet x) (Set.range c)
  rw [← count_univ] at hsum'
  apply Seven.copy_of_external_neighbors c hcyc 0
  rw [hc]
  omega

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
