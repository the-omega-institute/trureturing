/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual Kneser visibility on the post-subcubic interval. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityInterval
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Omega original.

The mutual part of Cicerone's Problem 1 (arXiv:2612.20000v1) on the interval
`(3 * n) / 2 < k + 10 ≤ 2 * n - 4` for `100 ≤ n`.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset DegreeTriple
open scoped BigOperators

noncomputable section

section ActiveTriples

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def ActiveTouchCap (c : ℕ) : Prop :=
  ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ c

private theorem active_triple_of_no_universal (hne : ∀ a, ¬G.IsUniversal a)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 4) (a : V) :
    ∃ T : Finset V, T.card = 3 ∧ a ∈ T ∧ (internal G T).card ≤ 1 := by
  have hna : ¬ ∀ b, a ≠ b → G.Adj a b := hne a
  push Not at hna
  obtain ⟨b, hab, hnab⟩ := hna
  -- If neither endpoint has a second nonneighbor, their incidence sets
  -- are disjoint and each contains at least order minus two edges.
  have hex : ∃ c, a ≠ c ∧ b ≠ c ∧ (¬G.Adj a c ∨ ¬G.Adj b c) := by
    by_contra! hc
    have hcard (v : V) (hv : ∀ c, a ≠ c → b ≠ c → G.Adj v c) :
        Fintype.card V - 2 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : univ \ ({a, b} : Finset V) ⊆ G.neighborFinset v := by
        intro c h
        have hn := (mem_sdiff.mp h).2
        exact (G.mem_neighborFinset v c).mpr (hv c
          (fun e => hn (by simp [← e])) (fun e => hn (by simp [← e])))
      have h := card_le_card hsub
      rwa [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab] at h
    have ha := hcard a (fun c hac hbc => (hc c hac hbc).1)
    have hb := hcard b (fun c hac hbc => (hc c hac hbc).2)
    have hd : Disjoint (G.incidenceFinset a) (G.incidenceFinset b) := by
      refine disjoint_left.mpr (fun e hea heb => ?_)
      rw [G.incidenceFinset_eq_filter, mem_filter] at hea heb
      have h := (Sym2.mem_and_mem_iff hab).mp ⟨hea.2, heb.2⟩
      exact hnab (SimpleGraph.mem_edgeFinset.mp (h ▸ hea.1))
    have hsub (v : V) : G.incidenceFinset v ⊆ G.edgeFinset := by
      rw [G.incidenceFinset_eq_filter]
      exact filter_subset _ _
    have hsum := card_le_card (union_subset (hsub a) (hsub b))
    rw [card_union_of_disjoint hd, G.card_incidenceFinset_eq_degree,
      G.card_incidenceFinset_eq_degree] at hsum
    omega
  obtain ⟨c, hac, hbc, hn⟩ := hex
  refine ⟨{a, b, c}, by simp [hab, hac, hbc], mem_insert_self _ _, ?_⟩
  rw [internal_triple_card G hab hac hbc, ite_eq_right hnab, Nat.zero_add]
  rcases hn with hn | hn <;> rw [ite_eq_right hn] <;> split_ifs <;> decide

private theorem degree_le_of_activeTouchCap {c : ℕ} (hcap : ActiveTouchCap G c)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 4) (hne : ∀ a, ¬G.IsUniversal a) :
    ∀ a, G.degree a ≤ c := by
  intro a
  obtain ⟨T, hT, ha, hi⟩ := active_triple_of_no_universal G hne he a
  exact (degree_le_touching G ha).trans (hcap T hT hi)

private theorem universal_of_dense_activeTouchCap (hn : 100 ≤ Fintype.card V)
    (hdense : 3 * Fintype.card V - 7 ≤ 2 * G.edgeFinset.card)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 4)
    (hcap : ActiveTouchCap G 8) : ∃ a, G.IsUniversal a := by
  by_contra! hne
  have hd := degree_le_of_activeTouchCap G hcap he hne
  let S : Finset V := {v | 2 < G.degree v}
  have hS : 16 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 2) G hd
    change 2 * G.edgeFinset.card ≤ Fintype.card V * 2 + (8 - 2) * S.card at h
    omega
  have hd' (a : V) : G.degree a ≤ 3 := by
    let U := S \ closedNeighbors G a
    have hU : 1 < U.card := by
      have h := card_sdiff_add_card_inter S (closedNeighbors G a)
      have hI := card_le_card (inter_subset_right (s₁ := S) (s₂ := closedNeighbors G a))
      rw [card_closedNeighbors] at hI
      have := hd a
      change U.card + (S ∩ closedNeighbors G a).card = S.card at h
      omega
    obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp hU
    obtain ⟨hab, hnab⟩ := outside_closedNeighbors G (mem_sdiff.mp hb).2
    obtain ⟨hac, hnac⟩ := outside_closedNeighbors G (mem_sdiff.mp hc).2
    have hi := internal_triple_card G hab hac hbc
    simp only [hnab, hnac, ite_false, Nat.zero_add] at hi
    have hI : (internal G {a, b, c}).card ≤ 1 := by rw [hi]; split_ifs <;> decide
    have ht := touching_add_internal G hab hac hbc
    have h := hcap {a, b, c} (by simp [hab, hac, hbc]) hI
    have hb' := (mem_filter.mp (mem_sdiff.mp hb).1).2
    have hc' := (mem_filter.mp (mem_sdiff.mp hc).1).2
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb, hab, _, hnab, _⟩ :=
    exists_outside_neighborhoods G S a a (by have := hd' a; omega)
  obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
    exists_outside_neighborhoods G S a b (by have := hd' a; have := hd' b; omega)
  have hi : (internal G {a, b, c}).card = 0 := by
    simp [internal_triple_card G hab hac hbc, hnab, hnac, hnbc]
  have ht := touching_add_internal G hab hac hbc
  have h := hcap {a, b, c} (by simp [hab, hac, hbc]) (by omega)
  have hda := (mem_filter.mp ha).2
  have hdb := (mem_filter.mp hb).2
  have hdc := (mem_filter.mp hc).2
  omega

private theorem residual_pair_bound (hn : 99 ≤ Fintype.card V)
    (hdense : Fintype.card V - 4 ≤ 2 * G.edgeFinset.card)
    (he : G.edgeFinset.card < Fintype.card V - 1)
    {c : ℕ} (hc : c ≤ 5) (hcap : ActiveTouchCap G c) :
    19 ≤ (univ.filter fun v => 0 < G.degree v).card ∧
      (∀ x, G.degree x ≤ c - 2) ∧
      ∀ x y, x ≠ y → G.degree x + G.degree y ≤ c - 1 + (if G.Adj x y then 1 else 0) := by
  have hne (x : V) : ¬ G.IsUniversal x := by
    intro hx
    have h := (G.degree_eq_card_sub_one x).mpr hx
    have hle := G.degree_le_card_edgeFinset (v := x)
    omega
  have hd := degree_le_of_activeTouchCap G hcap (by omega) hne
  have hd5 (x : V) : G.degree x ≤ 5 := (hd x).trans hc
  let P : Finset V := univ.filter fun v => 0 < G.degree v
  have hP : 19 ≤ P.card := by
    have h := degree_sum_le_of_degree_le (low := 0) G hd5
    change 2 * G.edgeFinset.card ≤ Fintype.card V * 0 + (5 - 0) * P.card at h
    omega
  have hpair (x y : V) (hxy : x ≠ y) :
      G.degree x + G.degree y ≤ c - 1 + (if G.Adj x y then 1 else 0) := by
    obtain ⟨z, hz, hxz, hyz, hnxz, hnyz⟩ :=
      exists_outside_neighborhoods G P x y (by have := hd5 x; have := hd5 y; omega)
    have ht := touching_triple G hxy hxz hyz hnxz hnyz
    have h := hcap {x, y, z} (by simp [hxy, hxz, hyz]) (internal_triple_le_one G hnxz hnyz)
    have hpos := (mem_filter.mp hz).2
    omega
  refine ⟨hP, fun x => ?_, hpair⟩
  obtain ⟨y, hy, hxy, _, hnxy, _⟩ :=
    exists_outside_neighborhoods G P x x (by have := hd5 x; omega)
  have h := hpair x y hxy
  have hpos := (mem_filter.mp hy).2
  rw [ite_eq_right hnxy, add_zero] at h
  omega

private theorem residual_edge_bounds (hn : 99 ≤ Fintype.card V)
    (hdense : Fintype.card V - 4 ≤ 2 * G.edgeFinset.card)
    (he : G.edgeFinset.card < Fintype.card V - 1)
    {c : ℕ} (hc : c ≤ 5) (hcap : ActiveTouchCap G c) :
    (c = 2 → False) ∧
    (c = 3 → 2 * G.edgeFinset.card ≤ Fintype.card V) ∧
    (c = 4 → 2 * G.edgeFinset.card ≤ Fintype.card V + 3) ∧
    (c = 5 → 2 * G.edgeFinset.card ≤ Fintype.card V + 6) := by
  obtain ⟨hP, hd, hpair⟩ := residual_pair_bound G hn hdense he hc hcap
  let S : Finset V := {v | 1 < G.degree v}
  have hS (x : V) : x ∈ S ↔ 1 < G.degree x := by simp [S]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc2
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (univ.filter fun v => 0 < G.degree v).card by omega)
    have := (mem_filter.mp hx).2
    have := hd x
    omega
  · intro hc3
    have h := degree_sum_le_of_degree_le (low := 1) G (fun x => show G.degree x ≤ 1 by
      have := hd x
      omega)
    simpa using h
  · intro hc4
    have hd2 (x : V) : G.degree x ≤ 2 := by have := hd x; omega
    have hcard : S.card ≤ 3 := by
      by_contra! hlarge
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
      have hsub : S ⊆ closedNeighbors G x := by
        intro y hy
        by_contra hy'
        obtain ⟨hxy, hnxy⟩ := outside_closedNeighbors G hy'
        have h := hpair x y hxy
        rw [ite_eq_right hnxy, add_zero] at h
        have := (hS x).mp hx
        have := (hS y).mp hy
        omega
      have h := card_le_card hsub
      rw [card_closedNeighbors] at h
      have := hd2 x
      omega
    have h := degree_sum_le_of_degree_le (low := 1) G hd2
    change 2 * G.edgeFinset.card ≤ Fintype.card V * 1 + (2 - 1) * S.card at h
    omega
  · intro hc5
    by_cases hall : ∀ x, G.degree x ≤ 2
    · have hcard : S.card ≤ 6 := by
        by_contra! hlarge
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
        have hxcard : (closedNeighbors G x).card ≤ 3 := by
          rw [card_closedNeighbors]
          have := hall x
          omega
        obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card
          (show (closedNeighbors G x).card < S.card by omega)
        obtain ⟨hxy, hnxy⟩ := outside_closedNeighbors G hy'
        obtain ⟨z, hz, hxz, hyz, hnxz, hnyz⟩ :=
          exists_outside_neighborhoods G S x y (by have := hall x; have := hall y; omega)
        have ht := touching_triple G hxy hxz hyz hnxz hnyz
        rw [ite_eq_right hnxy, add_zero] at ht
        have h := hcap {x, y, z} (by simp [hxy, hxz, hyz])
          (internal_triple_le_one G hnxz hnyz)
        have := (hS x).mp hx
        have := (hS y).mp hy
        have := (hS z).mp hz
        omega
      have h := degree_sum_le_of_degree_le (low := 1) G hall
      change 2 * G.edgeFinset.card ≤ Fintype.card V * 1 + (2 - 1) * S.card at h
      omega
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      have ha3 : G.degree a = 3 := by have := hd a; omega
      have hsub : S.erase a ⊆ G.neighborFinset a := by
        intro x hx
        obtain ⟨hxa, hx⟩ := mem_erase.mp hx
        have h := hpair a x (Ne.symm hxa)
        rw [G.mem_neighborFinset]
        by_contra hnax
        rw [ite_eq_right hnax, add_zero] at h
        have := (hS x).mp hx
        omega
      have hcard := card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, ha3] at hcard
      have hsum : ∑ x, G.degree x ≤ ∑ x, (1 + (if x ∈ S.erase a then 1 else 0) +
          (if x = a then 2 else 0)) := by
        apply sum_le_sum
        intro x _
        by_cases hxa : x = a
        · subst x
          simp [ha3]
        · have h := hpair a x (Ne.symm hxa)
          have hx2 : G.degree x ≤ 2 := by split_ifs at h <;> omega
          by_cases hx : x ∈ S
          · simp [mem_erase.mpr ⟨hxa, hx⟩, hxa, hx2]
          · have hx1 : G.degree x ≤ 1 := by have := (hS x).not.mp hx; omega
            simpa [hxa, hx] using hx1
      rw [G.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_add_distrib] at hsum
      have hfilter : (univ.filter fun x => ¬x = a ∧ x ∈ S) = S.erase a := by
        ext x
        simp
      simp [hfilter] at hsum
      omega

end ActiveTriples

section Leaves

variable {n : ℕ}

private abbrev Leaves (a : Fin n) := ↥(({a} : Set (Fin n))ᶜ)

open scoped Classical in
private theorem card_leaves (a : Fin n) : Fintype.card (Leaves a) = n - 1 := by
  rw [Fintype.card_compl_set, Fintype.card_fin]
  congr 1

open scoped Classical in
private theorem leaf_degree (G : SimpleGraph (Fin n)) {a : Fin n} (ha : G.IsUniversal a)
    (x : Leaves a) : G.degree x.val = (G.induce ({a} : Set (Fin n))ᶜ).degree x + 1 := by
  have hxa : x.val ≠ a := x.property
  have hmem : a ∈ G.neighborFinset x.val := (G.mem_neighborFinset _ _).mpr (ha hxa.symm).symm
  have hset : G.neighborFinset x.val ∩ (({a} : Set (Fin n))ᶜ).toFinset =
      (G.neighborFinset x.val).erase a := by
    ext v
    simp [and_comm]
  have h := congrArg Finset.card (G.map_neighborFinset_induce x)
  rw [hset, card_map, card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at h
  have hd : 0 < G.degree x.val := (ha hxa.symm).degree_pos_right
  omega

open scoped Classical in
private theorem leaf_triple_counts (G : SimpleGraph (Fin n)) {a : Fin n}
    (ha : G.IsUniversal a) {x y z : Leaves a} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let H := G.induce ({a} : Set (Fin n))ᶜ
    (internal G {x.val, y.val, z.val}).card = (internal H {x, y, z}).card ∧
      (touching G {x.val, y.val, z.val}).card = (touching H {x, y, z}).card + 3 := by
  intro H
  have hxy' := Subtype.val_injective.ne hxy
  have hxz' := Subtype.val_injective.ne hxz
  have hyz' := Subtype.val_injective.ne hyz
  have hi : (internal G {x.val, y.val, z.val}).card = (internal H {x, y, z}).card := by
    rw [internal_triple_card G hxy' hxz' hyz', internal_triple_card H hxy hxz hyz]
    congr 2
  refine ⟨hi, ?_⟩
  have h := touching_add_internal G hxy' hxz' hyz'
  have h' := touching_add_internal H hxy hxz hyz
  have hdx : G.degree x.val = H.degree x + 1 := leaf_degree G ha x
  have hdy : G.degree y.val = H.degree y + 1 := leaf_degree G ha y
  have hdz : G.degree z.val = H.degree z + 1 := leaf_degree G ha z
  rw [hi, hdx, hdy, hdz] at h
  omega

open scoped Classical in
private theorem active_triple_avoids_center (G : SimpleGraph (Fin n)) {a x y z : Fin n}
    (ha : G.IsUniversal a) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hi : (internal G {x, y, z}).card ≤ 1) : x ≠ a ∧ y ≠ a ∧ z ≠ a := by
  rw [internal_triple_card G hxy hxz hyz] at hi
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [ite_eq_left (ha hxy), ite_eq_left (ha hxz)] at hi
    omega
  · rintro rfl
    rw [ite_eq_left (ha hxy.symm).symm, ite_eq_left (ha hyz)] at hi
    omega
  · rintro rfl
    rw [ite_eq_left (ha hxz.symm).symm, ite_eq_left (ha hyz.symm).symm] at hi
    omega

open scoped Classical in
private theorem omission_capacity {n k d : ℕ} (hn : 100 ≤ n)
    (hlo : (3 * n) / 2 < k + 10) (hhi : k + 10 ≤ 2 * n - 4) (hd : d ≤ 3)
    {Y : Finset (Edge n)} (hy : Y.card = k + 6 + d) (hY : OmissionFeasible Y 2 k) :
    d ≠ 0 ∧ k + 6 + d ≤ (3 * n + 3 * d - 6) / 2 := by
  let G := omittedGraph Y
  have hG : G.edgeFinset.card = k + 6 + d := (omitted_card Y).trans hy
  have hcap : ActiveTouchCap G (5 + d) := by
    intro T hT hI
    have h := (omissionFeasible_iff_touching Y).mp hY T hT (by
      change 2 + (internal G T).card ≤ 3
      omega)
    change (touching G T).card + (k + 1) ≤ Y.card at h
    omega
  obtain ⟨a, ha⟩ := universal_of_dense_activeTouchCap G (by simpa) (by
    rw [Fintype.card_fin, hG]
    omega) (by rw [Fintype.card_fin, hG]; omega)
    (fun T hT hi => (hcap T hT hi).trans (by omega))
  let H := G.induce ({a} : Set (Fin n))ᶜ
  have hH : H.edgeFinset.card = k + 6 + d - (n - 1) := by
    change (G.induce ({a} : Set (Fin n))ᶜ).edgeFinset.card = _
    rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet,
      (G.degree_eq_card_sub_one a).mpr ha, Fintype.card_fin, hG]
  have hcapH : ActiveTouchCap H (2 + d) := by
    intro T hT hI
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
    obtain ⟨hi, ht⟩ := leaf_triple_counts G ha hxy hxz hyz
    have h := hcap {x.val, y.val, z.val}
      (by simp [Subtype.val_injective.ne hxy, Subtype.val_injective.ne hxz,
        Subtype.val_injective.ne hyz]) (by rwa [hi])
    change (touching G {x.val, y.val, z.val}).card =
      (touching H {x, y, z}).card + 3 at ht
    omega
  obtain ⟨h₂, h₃, h₄, h₅⟩ := residual_edge_bounds H
    (by rw [card_leaves]; omega) (by rw [card_leaves, hH]; omega)
    (by rw [card_leaves, hH]; omega) (by omega) hcapH
  have hd0 : d ≠ 0 := fun h => h₂ (by omega)
  refine ⟨hd0, ?_⟩
  have hsum : 2 * H.edgeFinset.card ≤ Fintype.card (Leaves a) + 3 * (d - 1) := by
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
    · simpa using h₃ rfl
    · exact h₄ rfl
    · exact h₅ rfl
  rw [card_leaves, hH] at hsum
  omega

end Leaves

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
