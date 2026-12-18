/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityTwoCenterMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityTwoCenterMatching
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual Kneser visibility on the two-center matching interval. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityInterval
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Omega original.

The mutual part of Cicerone's Problem 1 (arXiv:2612.20000v1) on the interval
`2 * n - 9 ≤ k ≤ 2 * n - 13 + (n - 2) / 2` for `100 ≤ n`.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.ActiveTriples

open Finset DegreeTriple

noncomputable section

section ActiveTriples

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every triple spanning at most one edge touches at most `c` edges. -/
def ActiveTouchCap (c : ℕ) : Prop :=
  ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ c

theorem active_triple_of_no_universal (hne : ∀ a, ¬G.IsUniversal a)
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

theorem degree_le_of_activeTouchCap {c : ℕ} (hcap : ActiveTouchCap G c)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 4) (hne : ∀ a, ¬G.IsUniversal a) :
    ∀ a, G.degree a ≤ c := by
  intro a
  obtain ⟨T, hT, ha, hi⟩ := active_triple_of_no_universal G hne he a
  exact (degree_le_touching G ha).trans (hcap T hT hi)

end ActiveTriples

open scoped Classical in
/-- Deleting one vertex reduces the order by one. -/
theorem card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (a : V) :
    Fintype.card (↥(({a} : Set V)ᶜ)) = Fintype.card V - 1 := by
  rw [Fintype.card_compl_set, Fintype.card_unique (α := ↥({a} : Set V))]

open scoped Classical in
theorem degree_induce_without_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a : V} (ha : G.IsUniversal a)
    (x : ↥(({a} : Set V)ᶜ)) :
    G.degree x.val = (G.induce ({a} : Set V)ᶜ).degree x + 1 := by
  have hxa : x.val ≠ a := x.property
  have hmem : a ∈ G.neighborFinset x.val := (G.mem_neighborFinset _ _).mpr (ha hxa.symm).symm
  have hset : G.neighborFinset x.val ∩ (({a} : Set V)ᶜ).toFinset =
      (G.neighborFinset x.val).erase a := by
    ext v
    simp [and_comm]
  have h := congrArg Finset.card (G.map_neighborFinset_induce x)
  rw [hset, card_map, card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at h
  have hd : 0 < G.degree x.val := (ha hxa.symm).degree_pos_right
  omega

open scoped Classical in
theorem triple_counts_induce_without_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a : V}
    (hdegree : ∀ x : ↥(({a} : Set V)ᶜ),
      G.degree x.val = (G.induce ({a} : Set V)ᶜ).degree x + 1)
    {x y z : ↥(({a} : Set V)ᶜ)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let H := G.induce ({a} : Set V)ᶜ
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
  have hdx : G.degree x.val = H.degree x + 1 := hdegree x
  have hdy : G.degree y.val = H.degree y + 1 := hdegree y
  have hdz : G.degree z.val = H.degree z + 1 := hdegree z
  rw [hi, hdx, hdy, hdz] at h
  omega

open scoped Classical in
theorem cap_induce_without_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a : V} (ha : G.IsUniversal a)
    {c : ℕ} (hcap : ActiveTouchCap G (c + 3)) :
    ActiveTouchCap (G.induce ({a} : Set V)ᶜ) c := by
  intro T hT hI
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  obtain ⟨hi, ht⟩ :=
    triple_counts_induce_without_universal G (degree_induce_without_universal G ha) hxy hxz hyz
  have h := hcap {x.val, y.val, z.val}
    (by simp [Subtype.val_injective.ne hxy, Subtype.val_injective.ne hxz,
      Subtype.val_injective.ne hyz]) (by rwa [hi])
  omega

open scoped Classical in
theorem card_induce_without_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a : V} (ha : G.IsUniversal a) :
    (G.induce ({a} : Set V)ᶜ).edgeFinset.card = G.edgeFinset.card - (Fintype.card V - 1) := by
  rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet,
    (G.degree_eq_card_sub_one a).mpr ha]

open scoped Classical in
theorem active_triple_avoids_center {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a x y z : V}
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

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.ActiveTriples

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset DegreeTriple ActiveTriples
open scoped BigOperators

noncomputable section

section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem independent_triple_of_large_set (S : Finset V) {d : ℕ}
    (hd : ∀ v, G.degree v ≤ d) (hS : 2 * d + 2 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb, hab, _, hnab, _⟩ :=
    exists_outside_neighborhoods G S a a (by have := hd a; omega)
  obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
    exists_outside_neighborhoods G S a b (by have := hd a; have := hd b; omega)
  exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hnab, hnac, hnbc⟩

private theorem cap_eight_impossible_of_all_active (hn : 100 ≤ Fintype.card V)
    (he : 2 * Fintype.card V ≤ G.edgeFinset.card) (hcap : ActiveTouchCap G 8)
    (hall : ∀ a, ∃ T : Finset V, T.card = 3 ∧ a ∈ T ∧ (internal G T).card ≤ 1) :
    False := by
  have hd (a : V) : G.degree a ≤ 8 := by
    obtain ⟨T, hT, ha, hi⟩ := hall a
    exact (degree_le_touching G ha).trans (hcap T hT hi)
  let S : Finset V := {v | 2 < G.degree v}
  have hS : 34 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 2) G hd
    change 2 * G.edgeFinset.card ≤ Fintype.card V * 2 + (8 - 2) * S.card at h
    omega
  have hex : ∃ a, 4 ≤ G.degree a := by
    by_contra! h
    have hsum := degree_sum_le_of_degree_le (low := 3) G
      (fun v => show G.degree v ≤ 3 by have := h v; omega)
    simp only [Nat.sub_self, Nat.zero_mul, add_zero] at hsum
    omega
  obtain ⟨a, ha⟩ := hex
  let U := S \ closedNeighbors G a
  have hU : 1 < U.card := by
    have h := card_sdiff_add_card_inter S (closedNeighbors G a)
    have hi := card_le_card (inter_subset_right (s₁ := S) (s₂ := closedNeighbors G a))
    rw [card_closedNeighbors] at hi
    change U.card + (S ∩ closedNeighbors G a).card = S.card at h
    have := hd a
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp hU
  obtain ⟨hab, hnab⟩ := outside_closedNeighbors G (mem_sdiff.mp hb).2
  obtain ⟨hac, hnac⟩ := outside_closedNeighbors G (mem_sdiff.mp hc).2
  have hi := internal_triple_card G hab hac hbc
  simp only [hnab, hnac, ite_false, Nat.zero_add] at hi
  have hI : (internal G {a, b, c}).card ≤ 1 := by rw [hi]; split_ifs <;> decide
  have ht := touching_add_internal G hab hac hbc
  have h := hcap {a, b, c} (by simp [hab, hac, hbc]) hI
  have hdb := (mem_filter.mp (mem_sdiff.mp hb).1).2
  have hdc := (mem_filter.mp (mem_sdiff.mp hc).1).2
  omega

private theorem cap_five_impossible_of_dense_no_universal (hn : 99 ≤ Fintype.card V)
    (hdense : Fintype.card V + 2 ≤ G.edgeFinset.card)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 4) (hcap : ActiveTouchCap G 5)
    (hne : ∀ a, ¬G.IsUniversal a) : False := by
  have hd := degree_le_of_activeTouchCap G hcap he hne
  let S : Finset V := {v | 1 < G.degree v}
  have hS : 12 < S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd
    change 2 * G.edgeFinset.card ≤ Fintype.card V * 1 + (5 - 1) * S.card at h
    omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hnab, hnac, hnbc⟩ :=
    independent_triple_of_large_set G S hd hS
  have ht := touching_triple G hab hac hbc hnac hnbc
  rw [ite_eq_right hnab, add_zero] at ht
  have h := hcap {a, b, c} (by simp [hab, hac, hbc]) (internal_triple_le_one G hnac hnbc)
  have hda := (mem_filter.mp ha).2
  have hdb := (mem_filter.mp hb).2
  have hdc := (mem_filter.mp hc).2
  omega

private theorem cap_two_impossible_of_sparse (hn : 98 ≤ Fintype.card V)
    (hlo : 3 ≤ G.edgeFinset.card) (hhi : 2 * G.edgeFinset.card ≤ Fintype.card V)
    (hcap : ActiveTouchCap G 2) : False := by
  have hne (x : V) : ¬G.IsUniversal x := by
    intro hx
    have h := (G.degree_eq_card_sub_one x).mpr hx
    have hle := G.degree_le_card_edgeFinset (v := x)
    omega
  have hd := degree_le_of_activeTouchCap G hcap (by omega) hne
  by_cases hex : ∃ a, G.degree a = 2
  · obtain ⟨a, ha⟩ := hex
    have hisolate : ∃ z, G.degree z = 0 := by
      by_contra! h
      have hsum : (∑ _ : V, 1) < ∑ v, G.degree v :=
        sum_lt_sum (fun v _ => Nat.one_le_iff_ne_zero.mpr (h v))
          ⟨a, mem_univ _, by omega⟩
      exact (Nat.not_lt_of_ge hhi) (by simpa [G.sum_degrees_eq_twice_card_edges] using hsum)
    obtain ⟨z, hz⟩ := hisolate
    obtain ⟨e, he, hnot⟩ := exists_mem_notMem_of_card_lt_card
      (show (G.incidenceFinset a).card < G.edgeFinset.card by
        rw [G.card_incidenceFinset_eq_degree, ha]
        omega)
    obtain ⟨x, y, rfl⟩ := Sym2.exists.mp (show ∃ e' : Sym2 V, e = e' from ⟨e, rfl⟩)
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    have hne' : a ≠ x ∧ a ≠ y := by
      simpa [G.incidenceFinset_eq_filter, he, Sym2.mem_iff, not_or] using hnot
    have hax := hne'.1
    have hxpos := hxy.degree_pos_left
    have haz : a ≠ z := by rintro rfl; omega
    have hxz : x ≠ z := by rintro rfl; omega
    have hnaz : ¬G.Adj a z := fun h => by have := h.degree_pos_right; omega
    have hnxz : ¬G.Adj x z := fun h => by have := h.degree_pos_right; omega
    have ht := touching_triple G hax haz hxz hnaz hnxz
    have h := hcap {a, x, z} (by simp [hax, haz, hxz]) (internal_triple_le_one G hnaz hnxz)
    by_cases hax' : G.Adj a x
    · have hxdeg : 2 ≤ G.degree x := by
        rw [← card_pair hne'.2, ← G.card_neighborFinset_eq_degree]
        exact card_le_card (by simp [insert_subset_iff, hax'.symm, hxy])
      rw [ite_eq_left hax'] at ht
      omega
    · rw [ite_eq_right hax', add_zero] at ht
      omega
  · have hd' (v : V) : G.degree v ≤ 1 := by
      have := hd v
      by_contra! h
      exact hex ⟨v, by omega⟩
    let S : Finset V := {v | 0 < G.degree v}
    have hS : 4 < S.card := by
      have h := degree_sum_le_of_degree_le (low := 0) G hd'
      change 2 * G.edgeFinset.card ≤ Fintype.card V * 0 + (1 - 0) * S.card at h
      omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hnab, hnac, hnbc⟩ :=
      independent_triple_of_large_set G S hd' hS
    have ht := touching_triple G hab hac hbc hnac hnbc
    rw [ite_eq_right hnab, add_zero] at ht
    have h := hcap {a, b, c} (by simp [hab, hac, hbc]) (internal_triple_le_one G hnac hnbc)
    have hda := (mem_filter.mp ha).2
    have hdb := (mem_filter.mp hb).2
    have hdc := (mem_filter.mp hc).2
    omega

open scoped Classical in
private theorem cap_eight_impossible_of_two_universal {n : ℕ} (hn : 100 ≤ n)
    (G : SimpleGraph (Fin n)) {a : Fin n} (ha : G.IsUniversal a)
    {b : ↥(({a} : Set (Fin n))ᶜ)} (hb : (G.induce ({a} : Set (Fin n))ᶜ).IsUniversal b)
    (hlo : 2 * n ≤ G.edgeFinset.card)
    (hhi : G.edgeFinset.card ≤ 2 * n - 3 + (n - 2) / 2)
    (hcap : ActiveTouchCap G 8) : False := by
  let H := G.induce ({a} : Set (Fin n))ᶜ
  let R := H.induce ({b} : Set (↥(({a} : Set (Fin n))ᶜ)))ᶜ
  have hH : H.edgeFinset.card = G.edgeFinset.card - (n - 1) := by
    rw [card_induce_without_universal G ha, Fintype.card_fin]
  have hR : R.edgeFinset.card = H.edgeFinset.card - (n - 2) := by
    have h := card_induce_without_universal H hb
    rw [card_compl_singleton, Fintype.card_fin] at h
    simp only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h ⊢
    omega
  have horder : Fintype.card (↥(({b} : Set (↥(({a} : Set (Fin n))ᶜ)))ᶜ)) = n - 2 := by
    rw [card_compl_singleton, card_compl_singleton, Fintype.card_fin]
    omega
  have hcapH : ActiveTouchCap H 5 := cap_induce_without_universal G ha hcap
  have hcapR : ActiveTouchCap R 2 := cap_induce_without_universal H hb hcapH
  exact cap_two_impossible_of_sparse R (by rw [horder]; omega) (by rw [hR, hH]; omega)
    (by rw [hR, hH, horder]; omega) hcapR

open scoped Classical in
private theorem cap_eight_impossible_of_dense {n : ℕ} (hn : 100 ≤ n)
    (G : SimpleGraph (Fin n)) (hlo : 2 * n ≤ G.edgeFinset.card)
    (hhi : G.edgeFinset.card ≤ 2 * n - 4 + (n - 2) / 2)
    (hcap : ActiveTouchCap G 8) : False := by
  by_cases hu : ∃ a, G.IsUniversal a
  · obtain ⟨a, ha⟩ := hu
    let H := G.induce ({a} : Set (Fin n))ᶜ
    by_cases hsecond : ∃ b, H.IsUniversal b
    · obtain ⟨b, hb⟩ := hsecond
      exact cap_eight_impossible_of_two_universal hn G ha hb hlo (by omega) hcap
    · push Not at hsecond
      have hH : H.edgeFinset.card = G.edgeFinset.card - (n - 1) := by
        rw [card_induce_without_universal G ha, Fintype.card_fin]
      exact cap_five_impossible_of_dense_no_universal H (by rw [card_compl_singleton, Fintype.card_fin]; omega)
        (by rw [card_compl_singleton, Fintype.card_fin, hH]; omega) (by rw [card_compl_singleton, Fintype.card_fin, hH]; omega)
        (cap_induce_without_universal G ha hcap) hsecond
  push Not at hu
  by_cases hall : ∀ a : Fin n,
      ∃ T : Finset (Fin n), T.card = 3 ∧ a ∈ T ∧ (internal G T).card ≤ 1
  · exact cap_eight_impossible_of_all_active G (by simpa) (by simpa) hcap hall
  push Not at hall
  obtain ⟨a, ha⟩ := hall
  have hna : ¬ ∀ b, a ≠ b → G.Adj a b := hu a
  push Not at hna
  obtain ⟨b, hab, hnab⟩ := hna
  have hcross (x : Fin n) (hax : a ≠ x) (hbx : b ≠ x) : G.Adj a x ∧ G.Adj b x := by
    by_contra h
    have hi := internal_triple_card G hab hax hbx
    rw [ite_eq_right hnab, Nat.zero_add] at hi
    have hlarge := ha {a, b, x} (by simp [hab, hax, hbx]) (mem_insert_self _ _)
    have hI : (internal G {a, b, x}).card ≤ 1 := by
      rw [hi]
      split_ifs with hax' hbx'
      · exact (h ⟨hax', hbx'⟩).elim
      all_goals decide
    omega
  -- Adding the center edge leaves the degrees and adjacencies of the leaves intact.
  let H := G ⊔ SimpleGraph.edge a b
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hHa : H.IsUniversal a := by
    intro x hax
    by_cases h : x = b
    · subst x
      exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
    · exact Or.inl (hcross x hax (Ne.symm h)).1
  have hHb' : H.IsUniversal b := by
    intro v hbv
    by_cases h : v = a
    · subst v
      exact (hHa hab).symm
    · exact Or.inl (hcross v (Ne.symm h) hbv).2
  let b' : ↥(({a} : Set (Fin n))ᶜ) := ⟨b, hab.symm⟩
  have hHb : (H.induce ({a} : Set (Fin n))ᶜ).IsUniversal b' := by
    intro x hbx
    exact hHb' (fun h => hbx (Subtype.ext h))
  have hH : H.edgeSet.ncard = G.edgeSet.ncard + 1 := by
    simpa only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using
      G.card_edgeFinset_sup_edge hnab hab
  have hadj {x y : Fin n} (hxa : x ≠ a) (hxb : x ≠ b) : H.Adj x y ↔ G.Adj x y := by
    simp [H, SimpleGraph.sup_adj, SimpleGraph.edge_adj, hxa, hxb]
  have hdeg {x : Fin n} (hxa : x ≠ a) (hxb : x ≠ b) : H.degree x = G.degree x := by
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext y
    rw [H.mem_neighborFinset, G.mem_neighborFinset, hadj hxa hxb]
  have hcapH : ActiveTouchCap H 8 := by
    intro T hT hI
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
    obtain ⟨hxa, hya, hza⟩ := active_triple_avoids_center H hHa hxy hxz hyz hI
    obtain ⟨hxb, hyb, hzb⟩ := active_triple_avoids_center H hHb' hxy hxz hyz hI
    have hi : (internal H {x, y, z}).card = (internal G {x, y, z}).card := by
      simp only [internal_triple_card _ hxy hxz hyz, hadj hxa hxb, hadj hya hyb]
    have ht := touching_add_internal H hxy hxz hyz
    rw [hi, hdeg hxa hxb, hdeg hya hyb, hdeg hza hzb] at ht
    have ht' := touching_add_internal G hxy hxz hyz
    have h := hcap {x, y, z} hT (by rw [hi] at hI; exact hI)
    omega
  simp only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hlo hhi
  apply cap_eight_impossible_of_two_universal hn H hHa hHb _ _ hcapH
  all_goals
    simp only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, hH]
    omega

open scoped Classical in
private theorem two_center_matching_omissions {n k : ℕ} (hn : 100 ≤ n)
    (hlo : 2 * n - 9 ≤ k) (hhi : k ≤ 2 * n - 13 + (n - 2) / 2) :
    ∃ Y : Finset (Edge n), Y.card = k + 10 ∧ OmissionFeasible Y 2 k := by
  let p := k + 13 - 2 * n
  have hp : 2 * p ≤ n - 2 := by dsimp [p]; omega
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  let A := SimpleGraph.starGraph a
  let B := SimpleGraph.starGraph b
  let R := offsetMatching n p
  let G := (A ⊔ B) ⊔ R
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : Fintype G.edgeSet := G.fintypeEdgeSet
  have ha : G.IsUniversal a :=
    SimpleGraph.starGraph_le_iff.mp (le_sup_left.trans le_sup_left)
  have hb : G.IsUniversal b :=
    SimpleGraph.starGraph_le_iff.mp (le_sup_right.trans le_sup_left)
  have hstarCard (v : Fin n) : (SimpleGraph.starGraph v).edgeFinset.card = n - 1 := by
    have h := (SimpleGraph.isTree_starGraph v).card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  have hAB : A ⊓ B = SimpleGraph.edge a b := by
    ext x y
    simp only [A, B, SimpleGraph.inf_adj, SimpleGraph.starGraph_adj, SimpleGraph.edge_adj]
    grind
  have hcardAB : (A ⊔ B).edgeFinset.card = 2 * n - 3 := by
    have h := card_union_add_card_inter A.edgeFinset B.edgeFinset
    rw [← SimpleGraph.edgeFinset_sup, ← SimpleGraph.edgeFinset_inf] at h
    have hedge : (A ⊓ B).edgeFinset = {s(a, b)} := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, hAB, SimpleGraph.edgeSet_edge_of_ne hab]
      simp
    rw [hedge, card_singleton, hstarCard a, hstarCard b] at h
    omega
  have hdis : Disjoint (A ⊔ B).edgeFinset R.edgeFinset := by
    apply disjoint_left.mpr
    intro e he hR
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hR' : R.Adj x y := SimpleGraph.mem_edgeFinset.mp hR
      change (_ ∧ _) ∨ (_ ∧ _) at hR'
      have hx : x.val < 2 * p := by rcases hR' with h | h <;> omega
      have hy : y.val < 2 * p := by rcases hR' with h | h <;> omega
      have he' : (A ⊔ B).Adj x y := SimpleGraph.mem_edgeFinset.mp he
      simp only [SimpleGraph.sup_adj, A, B, SimpleGraph.starGraph_adj] at he'
      rcases he' with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> dsimp [a, b] at hx hy <;> omega
  have hG : G.edgeFinset.card = k + 10 := by
    change ((A ⊔ B) ⊔ R).edgeFinset.card = _
    rw [SimpleGraph.edgeFinset_sup, card_union_of_disjoint hdis,
      hcardAB, offsetMatching_card (show 2 * p ≤ n by omega)]
    dsimp [p]
    omega
  let Y := graphOmissions G
  have hY : Y.card = k + 10 := (graphOmissions_card G).trans hG
  refine ⟨Y, hY, (omissionFeasible_iff_touching Y).mpr ?_⟩
  intro T hT hactive
  rw [show omittedGraph Y = G from graphOmissions_roundtrip G] at hactive ⊢
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  change 2 + (internal G {x, y, z}).card ≤ 3 at hactive
  obtain ⟨hxa, hya, hza⟩ := active_triple_avoids_center G ha hxy hxz hyz (by omega)
  obtain ⟨hxb, hyb, hzb⟩ := active_triple_avoids_center G hb hxy hxz hyz (by omega)
  have hd {v : Fin n} (hva : v ≠ a) (hvb : v ≠ b) : G.degree v ≤ 3 := by
    have h := degree_sup_le (A ⊔ B) R v
    have h' := degree_sup_le A B v
    have hA := SimpleGraph.degree_starGraph_of_ne_center hva
    have hB := SimpleGraph.degree_starGraph_of_ne_center hvb
    have hR := offsetMatching_degree_le n p v
    simp only [← SimpleGraph.ncard_neighborSet] at h h' hA hB hR ⊢
    change (G.neighborSet v).ncard ≤ ((A ⊔ B).neighborSet v).ncard + (R.neighborSet v).ncard at h
    change (A.neighborSet v).ncard = 1 at hA
    change (B.neighborSet v).ncard = 1 at hB
    change (R.neighborSet v).ncard ≤ 1 at hR
    omega
  have htouch := touching_add_internal G hxy hxz hyz
  have := hd hxa hxb
  have := hd hya hyb
  have := hd hza hzb
  change (touching G {x, y, z}).card + (k + 1) ≤ Y.card
  omega

/-- The greatest mutual shortest-path visibility cardinality on the subsequent
two-center interval in Cicerone's Problem 1. -/
theorem mutual_two_center_matching_exact (n k : ℕ) (hn : 100 ≤ n)
    (hlo : 2 * n - 9 ≤ k) (hhi : k ≤ 2 * n - 13 + (n - 2) / 2) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ MutualShortest X k}
      (n.choose 2 - (k + 10)) := by
  have hchoose : k + 10 ≤ commonNeighborCount n := by
    have hsmall := choose_ge_pred (n := n - 5) (by omega)
    rw [commonNeighborCount, show n - 3 = (n - 4) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_one_right, show n - 4 = (n - 5) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_one_right]
    change k + 10 ≤ (n - 5 + 1) + (n - 5 + (n - 5).choose 2)
    omega
  have hbudget : k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n := by
    omega
  have htotal := hchoose.trans (Nat.choose_le_choose 2 (show n - 3 ≤ n by omega))
  constructor
  · obtain ⟨Y, hY, hF⟩ := two_center_matching_omissions hn hlo hhi
    refine ⟨univ \ Y, ?_, (mutual_shortest_bridge _ hbudget).mpr
      ((tripleFeasible_compl_of_budget hbudget Y).mpr hF)⟩
    rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
  · rintro _ ⟨X, rfl, hX⟩
    by_contra! hlarge
    obtain ⟨Y, hy, hY⟩ := thin_to_omissions_of_budget (m := k + 9) hbudget
      (by omega) X ((mutual_shortest_bridge X hbudget).mp hX) (by omega)
    have hcard := (omitted_card Y).trans hy
    apply cap_eight_impossible_of_dense hn (omittedGraph Y) (by omega) (by omega)
    intro T hT hi
    have h := (omissionFeasible_iff_touching Y).mp hY T hT (by omega)
    omega

end

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
