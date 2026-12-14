/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OddNineDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: High-degree forcing for an octagon with at least nine odd pendant leaves. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Graph

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open SimpleGraph Finset
open Set hiding univ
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
      exact (mem_neighborsIn.mp hx).2.symm), Finset.card_singleton]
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

private theorem copy_of_attached_pathFive {G : SimpleGraph V}
    {A B : Finset V} {v a b c d e x y : V} {k : ℕ}
    (hA : k + 2 ≤ A.card) (hAv : v ∉ A) (hBv : v ∉ B) (hAB : Disjoint A B)
    (hva : ∀ u ∈ A, G.Adj v u) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hp : [a, b, c, d, e].Nodup) (hxa : G.Adj x a) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hey : G.Adj e y) :
    Seven.octagonPendant k ⊑ G := by
  have hsep {i j : V} (hi : i ∈ A) (hj : j ∈ B) : i ≠ j := by
    rintro rfl
    exact Finset.disjoint_left.mp hAB hi hj
  have hvA {i : V} (hi : i ∈ A) : v ≠ i := fun h => hAv (h ▸ hi)
  have hvB {i : V} (hi : i ∈ B) : v ≠ i := fun h => hBv (h ▸ hi)
  let f : Fin 8 → V := ![v, x, a, b, c, d, e, y]
  have hnodup : [v, x, a, b, c, d, e, y].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hp ⊢
    exact ⟨⟨hvA hx, hvB ha, hvB hb, hvB hc, hvB hd, hvB he, hvA hy⟩,
      ⟨hsep hx ha, hsep hx hb, hsep hx hc, hsep hx hd, hsep hx he, hxy⟩,
      ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, (hsep hy ha).symm⟩,
      ⟨hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, (hsep hy hb).symm⟩,
      ⟨hp.2.2.1.1, hp.2.2.1.2, (hsep hy hc).symm⟩,
      ⟨hp.2.2.2, (hsep hy hd).symm⟩, (hsep hy he).symm⟩
  have hf : f = [v, x, a, b, c, d, e, y].get := by
    funext i
    fin_cases i <;> rfl
  let cycle : Fin 8 ↪ V := ⟨f, hf ▸ List.nodup_iff_injective_get.mp hnodup⟩
  let leaves := A \ {x, y}
  have hs : k ≤ leaves.card := by
    have hsub : ({x, y} : Finset V) ⊆ A := by simp [Finset.insert_subset_iff, hx, hy]
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hxy] at h
    change leaves.card + 2 = A.card at h
    omega
  have hdis (i : Fin 8) : cycle i ∉ leaves := by
    intro h
    have hin := (Finset.mem_sdiff.mp h).1
    have hnot := (Finset.mem_sdiff.mp h).2
    fin_cases i
    exacts [hAv hin, hnot (by simp [cycle, f]), Finset.disjoint_left.mp hAB hin ha,
      Finset.disjoint_left.mp hAB hin hb, Finset.disjoint_left.mp hAB hin hc,
      Finset.disjoint_left.mp hAB hin hd, Finset.disjoint_left.mp hAB hin he, hnot (by simp [cycle, f])]
  have hsub : (↑leaves : Set V) ⊆ G.neighborSet (cycle 0) \ range cycle := by
    rintro u hu
    refine ⟨hva _ (Finset.mem_sdiff.mp hu).1, ?_⟩
    rintro ⟨i, rfl⟩
    exact hdis i hu
  refine Seven.copy_of_external_neighbors cycle (fun i => ?_) 0
    (by exact (by simpa using hs : k ≤ (↑leaves : Set V).ncard).trans (ncard_le_ncard hsub))
  · fin_cases i
    exacts [hva x hx, hxa, hab, hbc, hcd, hde, hey, (hva y hy).symm]
private theorem no_pathFive_of_attachments {G : SimpleGraph V} {v : V} {k : ℕ}
    (hk : 1 ≤ k)
    (hA : 5 ≤ (neighborsIn Gᶜ v univ).card)
    (hB : k + 2 ≤ (neighborsIn G v univ).card)
    (hd : k + 4 ≤ (neighborsIn G v univ).card ∨
      (neighborsIn G v univ).card = (neighborsIn Gᶜ v univ).card)
    (hmin : ∀ x, (neighborsIn Gᶜ v univ).card ≤ count G x univ)
    (hmax : ∀ x, count G x univ ≤ (neighborsIn G v univ).card)
    (hr : ¬ Seven.octagonPendant k ⊑ G) (hb : ¬ Seven.octagonPendant k ⊑ Gᶜ) :
    ¬ HasPathFive G (neighborsIn Gᶜ v univ) (neighborsIn Gᶜ v univ) := by
  let A := neighborsIn Gᶜ v univ
  let B := neighborsIn G v univ
  change 5 ≤ A.card at hA
  change k + 2 ≤ B.card at hB
  change k + 4 ≤ B.card ∨ B.card = A.card at hd
  change ∀ x, A.card ≤ count G x univ at hmin
  change ∀ x, count G x univ ≤ B.card at hmax
  have hvA : v ∉ A := by simp [A]
  have hvB : v ∉ B := by simp [B]
  have hAB : Disjoint A B := (neighbors_disjoint G v Finset.univ).symm
  have hvred : ∀ x ∈ B, G.Adj v x := fun _ hx => (mem_neighborsIn.mp hx).2
  have hattach {a b c e f x y : V}
      (ha : a ∈ A) (hb' : b ∈ A) (hc : c ∈ A) (he : e ∈ A) (hf : f ∈ A)
      (hp : [a,b,c,e,f].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
      (hce : G.Adj c e) (hef : G.Adj e f)
      (hx : x ∈ neighborsIn G a B) (hy : y ∈ neighborsIn G f B) (hne : x ≠ y) : False :=
    hr (copy_of_attached_pathFive hB hvB hvA hAB.symm hvred
      (mem_neighborsIn.mp hx).1 (mem_neighborsIn.mp hy).1 hne ha hb' hc he hf hp
      (mem_neighborsIn.mp hx).2.symm hab hbc hce hef (mem_neighborsIn.mp hy).2)
  have htotal {x : V} (hx : x ∈ A) :
      count G x B + count G x A = count G x Finset.univ := (count_across_partition hx).symm
  have hone {x : V} (hx : x ∈ A) : (neighborsIn G x B).Nonempty := by
    have h := htotal hx
    have h' := count_add_one_le (G := G) hx
    exact Finset.card_pos.mp (by change 0 < count G x B; have := hmin x; omega)
  have hfull {x : V} (hx : x ∈ A) (hle : count G x B ≤ 1) : IsFull G A x := by
    intro y hy hne
    by_contra h
    have hs : neighborsIn G x A ⊆ (A.erase x).erase y := by
      intro z hz
      obtain ⟨hzA, hxz⟩ := mem_neighborsIn.mp hz
      exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hxz), Finset.mem_erase.mpr ⟨hxz.ne.symm, hzA⟩⟩
    have hle' := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy⟩),
      Finset.card_erase_of_mem hx] at hle'
    change count G x A ≤ A.card - 1 - 1 at hle'
    have := hmin x
    have := htotal hx
    omega
  have hends {a b c e f : V}
      (ha : a ∈ A) (hb' : b ∈ A) (hc : c ∈ A) (he : e ∈ A) (hf : f ∈ A)
      (hp : [a,b,c,e,f].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
      (hce : G.Adj c e) (hef : G.Adj e f) :
      ∃ z ∈ B, neighborsIn G a B = {z} ∧ neighborsIn G f B = {z} := by
    obtain ⟨z, hz⟩ := hone hf
    have hza : ∀ x ∈ neighborsIn G a B, x = z := fun _ hx => by
      by_contra hne
      exact hattach ha hb' hc he hf hp hab hbc hce hef hx hz hne
    obtain ⟨x, hx⟩ := hone ha
    have hza' : z ∈ neighborsIn G a B := hza x hx ▸ hx
    have hzf : ∀ y ∈ neighborsIn G f B, y = z := fun _ hy => by
      by_contra hne
      exact hattach ha hb' hc he hf hp hab hbc hce hef hza' hy (Ne.symm hne)
    refine ⟨z, (mem_neighborsIn.mp hz).1, ?_, ?_⟩
    · ext w
      simp only [Finset.mem_singleton]
      exact ⟨hza w, fun h => h.symm ▸ hza'⟩
    · ext w
      simp only [Finset.mem_singleton]
      exact ⟨hzf w, fun h => h.symm ▸ hz⟩
  rintro ⟨a, ha, b, hb', c, hc, e, he, f, hf, hp, hab, hbc, hce, hef⟩
  obtain ⟨z, hzB, hza, hzf⟩ := hends ha hb' hc he hf hp hab hbc hce hef
  have haf : a ≠ f := by
    intro hh
    exact (List.nodup_cons.mp hp).1 (by simp [hh])
  have hau := hfull ha (by change (neighborsIn G a B).card ≤ 1; simp [hza])
  have hfu := hfull hf (by change (neighborsIn G f B).card ≤ 1; simp [hzf])
  have hcommon : ∀ x ∈ A, neighborsIn G x B = {z} := by
    intro x hx
    by_cases hxa : x = a
    · simpa [hxa] using hza
    by_cases hxf : x = f
    · simpa [hxf] using hzf
    obtain ⟨y, hy, hny⟩ := pick_outside_list (s := A) [x, a, f] (by simp; omega)
    obtain ⟨w, hw, hnw⟩ := pick_outside_list (s := A) [x, a, f, y] (by simp; omega)
    simp at hny hnw
    have hpath : [x, a, y, f, w].Nodup := by
      simp [List.nodup_cons, hxa, Ne.symm hny.1, hxf, Ne.symm hnw.1, Ne.symm hny.2.1,
        haf, Ne.symm hnw.2.1, hny.2.2, Ne.symm hnw.2.2.2, Ne.symm hnw.2.2.1]
    obtain ⟨_, _, hxone, _⟩ := hends hx ha hy hf hw hpath
      (hau x hx (Ne.symm hxa)).symm (hau y hy (Ne.symm hny.2.1))
      (hfu y hy (Ne.symm hny.2.2)).symm (hfu w hw (Ne.symm hnw.2.2.1))
    have hxu := hfull hx (by change (neighborsIn G x B).card ≤ 1; simp [hxone])
    have hpath' : [x, y, f, w, a].Nodup := by
      simp [List.nodup_cons, hxa, Ne.symm hny.1, hxf, Ne.symm hnw.1, hny.2.1,
        Ne.symm haf, hnw.2.1, hny.2.2, Ne.symm hnw.2.2.2, Ne.symm hnw.2.2.1]
    obtain ⟨z', _, hxx, haa⟩ := hends hx hy hf hw ha hpath'
      (hxu y hy (Ne.symm hny.1)) (hfu y hy (Ne.symm hny.2.2)).symm
      (hfu w hw (Ne.symm hnw.2.2.1)) (hau w hw (Ne.symm hnw.2.1)).symm
    have hzz : z' = z := by simpa using haa.symm.trans hza
    simpa [hzz] using hxx
  have hAz : ∀ x ∈ A, G.Adj z x := by
    intro x hx
    have hz : z ∈ neighborsIn G x B := by rw [hcommon x hx]; simp
    exact (mem_neighborsIn.mp hz).2.symm
  rcases hd with hd | hd
  · let A' := (↑A : Set V)
    let B' := (↑(B.erase z) : Set V)
    have hB' : B'.ncard = B.card - 1 := by
      dsimp [B']; rw [ncard_coe_finset, Finset.card_erase_of_mem hzB]
    obtain ⟨p, hp⟩ := YoshidaTargetRamsey.vertices_in (s := A') (k := 4) (by dsimp [A']; rw [ncard_coe_finset]; omega)
    obtain ⟨q, hq⟩ := YoshidaTargetRamsey.vertices_in (s := B') (k := 4) (by omega)
    have hdis : Disjoint (range p) (range q) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Finset.disjoint_left.mp hAB (hp i) (Finset.mem_of_mem_erase (hj ▸ hq j))
    have hBlue (x : V) (hx : x ∈ A') (y : V) (hy : y ∈ B') : Gᶜ.Adj x y := by
      refine ⟨fun e => Finset.disjoint_left.mp hAB hx (e.symm ▸ Finset.mem_of_mem_erase hy), ?_⟩
      intro hG
      have hy' : y ∈ neighborsIn G x B := mem_neighborsIn.mpr ⟨Finset.mem_of_mem_erase hy, hG⟩
      rw [hcommon x hx, Finset.mem_singleton] at hy'
      exact (Finset.mem_erase.mp hy).1 hy'
    let alt : Fin 8 ≃ Fin 4 ⊕ Fin 4 :=
      Equiv.ofBijective (![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2,
        Sum.inl 3, Sum.inr 3]) (by decide)
    let cycle : Fin 8 ↪ V :=
      alt.toEmbedding.trans ⟨Sum.elim p q, Sum.elim_injective.mpr ⟨p.injective, q.injective,
        fun i j h => Set.disjoint_left.mp hdis ⟨i,rfl⟩ ⟨j,h.symm⟩⟩⟩
    have hcycle (i : Fin 8) : Gᶜ.Adj (cycle i) (cycle (i + 1)) := by
      have hh (i j : Fin 4) := hBlue (p i) (hp i) (q j) (hq j)
      fin_cases i
      exacts [hh 0 0, (hh 1 0).symm, hh 1 1, (hh 2 1).symm, hh 2 2, (hh 3 2).symm,
        hh 3 3, (hh 0 3).symm]
    apply hb
    apply Seven.copy_of_external_neighbors cycle hcycle 0
    have hsub : insert v (B' \ range q) ⊆ Gᶜ.neighborSet (cycle 0) \ range cycle := by
      have hrange : range cycle = range p ∪ range q := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          cases h : alt i with
          | inl j => exact Or.inl ⟨j, by simp [cycle, h]⟩
          | inr j => exact Or.inr ⟨j, by simp [cycle, h]⟩
        · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨alt.symm (.inl i), by simp [cycle]⟩
          · exact ⟨alt.symm (.inr j), by simp [cycle]⟩
      rw [hrange]
      intro y hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact ⟨(mem_neighborsIn.mp (hp 0)).2.symm, fun h => h.elim
          (fun ⟨i, hi⟩ => hvA (hi ▸ hp i))
          (fun ⟨i, hi⟩ => hvB (hi ▸ Finset.mem_of_mem_erase (hq i)))⟩
      · exact ⟨hBlue _ (hp 0) _ hy.1, fun h => h.elim
          (fun ⟨i, hi⟩ => Finset.disjoint_left.mp hAB (hi ▸ hp i) (Finset.mem_of_mem_erase hy.1)) hy.2⟩
    have hcard := ncard_le_ncard hsub
    rw [ncard_insert_of_notMem (fun hv => hvB (Finset.mem_of_mem_erase hv.1)),
      ncard_sdiff (range_subset_iff.mpr hq), hB', ncard_range_of_injective q.injective, Nat.card_fin] at hcard
    omega
  · have hsub : insert v A ⊆ neighborsIn G z Finset.univ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [ (hvred z hzB).symm ]
      · simp [hAz x hx]
    have hd' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvA] at hd'
    have := hmax z
    change A.card + 1 ≤ count G z Finset.univ at hd'
    omega


omit [Fintype V] in
private theorem hasPathFive_of_copy {G : SimpleGraph V} {A : Finset V}
    (h : pathGraph 5 ⊑ G.induce (↑A : Set V)) : HasPathFive G A A := by
  obtain ⟨f⟩ := h
  have hinj : Function.Injective (fun i => (f i).val) :=
    fun _ _ h => f.injective (Subtype.ext h)
  have he (i : Fin 4) : G.Adj (f i.castSucc).val (f i.succ).val :=
    f.toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl))
  refine ⟨_, (f 0).property, _, (f 1).property, _, (f 2).property, _, (f 3).property,
    _, (f 4).property, ?_, he 0, he 1, he 2, he 3⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  repeat' apply And.intro
  all_goals first | exact not_false | apply hinj.ne; decide

private theorem degree_sum_opposite_neighbors {G : SimpleGraph V} {v : V} :
    (∑ x ∈ neighborsIn Gᶜ v univ, count G x univ) =
    (∑ x ∈ neighborsIn Gᶜ v univ, count G x (neighborsIn Gᶜ v univ)) +
      crossingEdges G (neighborsIn Gᶜ v univ) (neighborsIn G v univ) := by
  have h := sum_congr (s₁ := neighborsIn Gᶜ v univ) rfl
    (fun _ hx => count_across_partition (G := G) hx)
  rw [sum_add_distrib, Nat.add_comm] at h
  exact h

omit [Fintype V] in
private theorem opposite_crossing_count {G : SimpleGraph V} {A B : Finset V}
    (hdis : Disjoint A B) : crossingEdges G A B + crossingEdges Gᶜ B A = A.card * B.card := by
  change (∑ x ∈ A, count G x B) + (∑ x ∈ B, count Gᶜ x A) = _
  rw [count_comm Gᶜ B A, ← sum_add_distrib]
  have h (x : V) (hx : x ∈ A) : count G x B + count Gᶜ x B = B.card :=
    count_compl G (disjoint_left.mp hdis hx)
  rw [sum_congr rfl h]
  simp

private theorem copy_of_maximum_degree_odd_octagon {G : SimpleGraph V} {v : V} {k : ℕ}
    (hk : 9 ≤ k) (ho : Odd k) (horder : Fintype.card V = 2 * k + 7)
    (hmaxR : ∀ x, count G x univ ≤ count G v univ)
    (hmaxB : ∀ x, count Gᶜ x univ ≤ count G v univ) :
    Seven.octagonPendant k ⊑ G ∨ Seven.octagonPendant k ⊑ Gᶜ := by
  classical
  let A := neighborsIn Gᶜ v univ
  let B := neighborsIn G v univ
  have hcard := degree_sum_compl G v
  change B.card + A.card + 1 = Fintype.card V at hcard
  change ∀ x, count G x univ ≤ B.card at hmaxR
  change ∀ x, count Gᶜ x univ ≤ B.card at hmaxB
  have hab : A.card ≤ B.card := hmaxB v
  by_cases hh : k + 7 ≤ B.card
  · exact copy_of_high_degree_odd_octagon hk ho horder hh
  by_contra h
  have hred : ¬ Seven.octagonPendant k ⊑ G := fun hR => h (Or.inl hR)
  have hblue : ¬ Seven.octagonPendant k ⊑ Gᶜ := fun hB => h (Or.inr hB)
  have hminR (x : V) : A.card ≤ count G x univ := by
    have := degree_sum_compl G x
    have := hmaxB x
    omega
  have hminB (x : V) : A.card ≤ count Gᶜ x univ := by
    have := degree_sum_compl G x
    have := hmaxR x
    omega
  have hA : k ≤ A.card := by omega
  have hNoA : ¬ pathGraph 5 ⊑ G.induce (↑A : Set V) := by
    exact fun h => no_pathFive_of_attachments (by omega : 1 ≤ k)
      (show 5 ≤ A.card by omega) (show k + 2 ≤ B.card by omega)
      (show k + 4 ≤ B.card ∨ B.card = A.card by omega) hminR hmaxR hred hblue
      (hasPathFive_of_copy h)
  have hIntA := sum_count_le_of_no_short_path (m := 5) (by decide) (by decide) hNoA
  change (∑ x ∈ A, count G x A) ≤ 3 * A.card at hIntA
  have hSumA : A.card * A.card ≤ ∑ x ∈ A, count G x univ := by
    simpa using (sum_le_sum (s := A) (f := fun _ => A.card) (fun x _ => hminR x))
  rw [degree_sum_opposite_neighbors (G := G) (v := v)] at hSumA
  change A.card * A.card ≤ (∑ x ∈ A, count G x A) + crossingEdges G A B at hSumA
  by_cases heq : B.card = A.card
  · have hNoB : ¬ pathGraph 5 ⊑ Gᶜ.induce (↑B : Set V) := by
      intro hP
      have havoid : ¬ HasPathFive Gᶜ B B := by
        simpa only [compl_compl] using
          (no_pathFive_of_attachments (G := Gᶜ) (v := v) (by omega : 1 ≤ k)
            (by rw [compl_compl]; change 5 ≤ B.card; omega)
            (show k + 2 ≤ A.card by omega)
            (Or.inr (by rw [compl_compl]; exact heq.symm))
            (by rw [compl_compl]; change ∀ x, B.card ≤ count Gᶜ x univ; rw [heq]; exact hminB)
            (by change ∀ x, count Gᶜ x univ ≤ A.card; rwa [← heq])
            hblue (by rwa [compl_compl]))
      exact havoid (hasPathFive_of_copy hP)
    have hIntB := sum_count_le_of_no_short_path (m := 5) (by decide) (by decide) hNoB
    change (∑ x ∈ B, count Gᶜ x B) ≤ 3 * B.card at hIntB
    have hSumB : B.card * B.card ≤ ∑ x ∈ B, count Gᶜ x univ := by
      simpa using (sum_le_sum (s := B) (f := fun _ => B.card)
        (fun x _ => heq ▸ hminB x : ∀ x ∈ B, B.card ≤ count Gᶜ x univ))
    have hSumEq := degree_sum_opposite_neighbors (G := Gᶜ) (v := v)
    rw [compl_compl] at hSumEq
    rw [hSumEq] at hSumB
    change B.card * B.card ≤ (∑ x ∈ B, count Gᶜ x B) + crossingEdges Gᶜ B A at hSumB
    have hcross := opposite_crossing_count (G := G) (A := A) (B := B) (neighbors_disjoint G v univ).symm
    have hmul : 9 * A.card ≤ A.card * A.card := Nat.mul_le_mul_right _ (by omega)
    rw [heq] at hIntB hSumB hcross
    omega
  · have hcap := crossingEdges_add_six_le_of_no_path (G := G) (A := A) (B := B)
      (by omega) (by omega) (no_crossingPath_of_pendant_avoidance (by change k + 4 ≤ B.card; omega) hred)
    have hmul : 9 * A.card ≤ A.card * A.card := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Every coloring on `2*k+7` vertices contains an ordinary monochromatic
octagon with `k` pendant leaves when `k` is odd and at least nine. -/
theorem ordinaryForces_octagonPendant {k : ℕ} (hk : 9 ≤ k) (ho : Odd k) :
    YoshidaTargetRamsey.OrdinaryForces (Seven.octagonPendant k) (2 * k + 7) := by
  classical
  intro R
  let d (x : Fin (2 * k + 7)) := max (count R x univ) (count Rᶜ x univ)
  obtain ⟨v, -, hv⟩ := exists_max_image univ d (univ_nonempty : (univ : Finset (Fin (2 * k + 7))).Nonempty)
  have h (x : Fin (2 * k + 7)) : count R x univ ≤ d v ∧ count Rᶜ x univ ≤ d v :=
    ⟨(le_max_left _ _).trans (hv x (mem_univ _)), (le_max_right _ _).trans (hv x (mem_univ _))⟩
  have horder : Fintype.card (Fin (2 * k + 7)) = 2 * k + 7 := Fintype.card_fin _
  have hcopy : Seven.octagonPendant k ⊑ R ∨ Seven.octagonPendant k ⊑ Rᶜ := by
    by_cases hc : count Rᶜ v univ ≤ count R v univ
    · have hd : d v = count R v univ := max_eq_left hc
      exact copy_of_maximum_degree_odd_octagon hk ho horder
        (fun x => hd ▸ (h x).1) (fun x => hd ▸ (h x).2)
    · have hd : d v = count Rᶜ v univ := max_eq_right (Nat.le_of_not_ge hc)
      rcases copy_of_maximum_degree_odd_octagon (G := Rᶜ) hk ho horder
          (fun x => hd ▸ (h x).2) (fun x => by rw [compl_compl]; exact hd ▸ (h x).1) with h | h
      · exact Or.inr h
      · exact Or.inl (by rwa [compl_compl] at h)
  rcases hcopy with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

omit [Fintype V]

private def cliqueSide {m : ℕ} : Fin m ⊕ Fin m → Bool
  | .inl _ => false
  | .inr _ => true

private def twoCliques (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj x y := x ≠ y ∧ cliqueSide x = cliqueSide y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private theorem injective_clique_index {m : ℕ} {b : Bool} :
    Function.Injective (fun x : {x : Fin m ⊕ Fin m // cliqueSide x = b} =>
      Sum.elim id id x.val) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  apply Subtype.ext
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl h
  · change false = b at hx
    change true = b at hy
    exact (Bool.false_ne_true (hx.trans hy.symm)).elim
  · change true = b at hx
    change false = b at hy
    exact (Bool.false_ne_true (hy.trans hx.symm)).elim
  · exact congrArg Sum.inr h

private theorem cycle_edge (k : ℕ) (i : Fin 8) :
    (Seven.octagonPendant k).Adj (.inl i) (.inl (i + 1)) := Or.inl rfl

private theorem pendant_edge (k : ℕ) (i : Fin k) :
    (Seven.octagonPendant k).Adj (.inl 0) (.inr i) := rfl

private theorem no_octagonPendant_in_twoCliques (k : ℕ) (b : Bool) :
    ¬ Seven.octagonPendant k ⊑ YoshidaTargetRamsey.colorGraph (twoCliques (k + 3)) b := by
  rintro ⟨f⟩
  let side (v : Fin 8 ⊕ Fin k) := cliqueSide (f v)
  cases b with
  | true =>
    have hc (i : Fin 8) : side (.inl i) = side (.inl (i + 1)) :=
      (f.toHom.map_adj (cycle_edge k i)).2
    have hl (i : Fin k) : side (.inl 0) = side (.inr i) :=
      (f.toHom.map_adj (pendant_edge k i)).2
    have hall (x : Fin 8 ⊕ Fin k) : side x = side (.inl 0) := by
      rcases x with i | i
      · have h0 := hc 0
        have h1 := hc 1
        have h2 := hc 2
        have h3 := hc 3
        have h4 := hc 4
        have h5 := hc 5
        have h6 := hc 6
        fin_cases i <;> grind
      · exact (hl i).symm
    have hcap := Fintype.card_le_of_injective
      (fun x => (⟨f x, hall x⟩ : {u // cliqueSide u = side (.inl 0)}))
      (fun _ _ h => f.injective (congrArg Subtype.val h))
    have hside := Fintype.card_le_of_injective _ (injective_clique_index (m := k + 3) (b := side (.inl 0)))
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcap
    rw [Fintype.card_fin] at hside
    omega
  | false =>
    have hdiff {x y : Fin 8 ⊕ Fin k} (h : (Seven.octagonPendant k).Adj x y) :
        side x ≠ side y := by
      have hh := f.toHom.map_adj h
      exact fun he => hh.2 ⟨hh.1, he⟩
    let oddIndex (i : Fin 4) : Fin 8 := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
    let opp : Fin 4 ⊕ Fin k ↪ Fin 8 ⊕ Fin k := ⟨Sum.map oddIndex id, by
      rintro (i | i) (j | j) h
      · have he : oddIndex i = oddIndex j := Sum.inl.inj h
        apply congrArg Sum.inl
        apply Fin.ext
        have := congrArg Fin.val he
        change 2 * i.val + 1 = 2 * j.val + 1 at this
        omega
      · cases h
      · cases h
      · exact congrArg Sum.inr (Sum.inr.inj h)⟩
    have hall (x : Fin 4 ⊕ Fin k) : side (opp x) = !(side (.inl 0)) := by
      rcases x with i | i
      · change side (.inl (oddIndex i)) = !(side (.inl 0))
        have h0 := hdiff (cycle_edge k 0)
        have h1 := hdiff (cycle_edge k 1)
        have h2 := hdiff (cycle_edge k 2)
        have h3 := hdiff (cycle_edge k 3)
        have h4 := hdiff (cycle_edge k 4)
        have h5 := hdiff (cycle_edge k 5)
        have h6 := hdiff (cycle_edge k 6)
        fin_cases i <;> grind
      · have hi := hdiff (pendant_edge k i)
        change side (.inr i) = !(side (.inl 0))
        grind
    have hcap := Fintype.card_le_of_injective
      (fun x => (⟨f (opp x), hall x⟩ : {u // cliqueSide u = !(side (.inl 0))}))
      (fun _ _ h => opp.injective (f.injective (congrArg Subtype.val h)))
    have hside := Fintype.card_le_of_injective _
      (injective_clique_index (m := k + 3) (b := !(side (.inl 0))))
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcap
    rw [Fintype.card_fin] at hside
    omega

private theorem not_ordinaryForces_octagonPendant {k n : ℕ} (hn : n ≤ 2 * k + 6) :
    ¬ YoshidaTargetRamsey.OrdinaryForces (Seven.octagonPendant k) n := by
  intro h
  let e : Fin n ↪ Fin (k + 3) ⊕ Fin (k + 3) :=
    (Fin.castLEEmb (by omega)).trans finSumFinEquiv.symm.toEmbedding
  obtain ⟨b, ⟨f⟩⟩ := h ((twoCliques (k + 3)).comap e)
  apply no_octagonPendant_in_twoCliques k b
  refine ⟨⟨⟨fun i => e (f i), ?_⟩, e.injective.comp f.injective⟩⟩
  intro i j hij
  have he := f.toHom.map_adj hij
  cases b
  · exact ⟨e.injective.ne he.1, he.2⟩
  · exact he

/-- The ordinary Ramsey number of an octagon with `k` pendant leaves is
`2*k+7` for every odd `k` of at least nine. -/
theorem ramsey_octagonPendant {k : ℕ} (hk : 9 ≤ k) (ho : Odd k) :
    IsLeast {n : ℕ | 0 < n ∧ YoshidaTargetRamsey.OrdinaryForces (Seven.octagonPendant k) n}
      (2 * k + 7) := by
  refine ⟨⟨by omega, ordinaryForces_octagonPendant hk ho⟩, ?_⟩
  intro n hn
  by_contra h
  exact not_ordinaryForces_octagonPendant (by omega) hn.2

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
