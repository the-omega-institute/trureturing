/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual Kneser visibility on the post-subcubic interval. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityInterval
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Prod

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

section ResidualWitnesses

variable {V : Type*} [Fintype V] [DecidableEq V]

private def triangles (i : ℕ) : SimpleGraph (Fin i × Fin 3) :=
  (⊥ : SimpleGraph (Fin i)).boxProd (SimpleGraph.completeGraph (Fin 3))

open scoped Classical in
private theorem triangles_degree (i : ℕ) (x : Fin i × Fin 3) : (triangles i).degree x = 2 := by
  rw [triangles, SimpleGraph.degree_boxProd]
  simp

open scoped Classical in
/-- A touched triangle uses at most one more edge than the number of its selected
vertices. For three selected vertices, the internal edges account for this bound. -/
private theorem triangle_matching_witness {i q : ℕ} (hi : i ≤ 2)
    (hq : 3 * i ≤ q) (hV : Fintype.card V = q) :
    ∃ G : SimpleGraph V, G.edgeFinset.card = (q + 3 * i) / 2 ∧
      ∀ T : Finset V, T.card = 3 → (touching G T).card ≤ 3 + i := by
  let r := q - 3 * i
  let M := offsetMatching r (r / 2)
  let S := (triangles i).sum M
  let e : (Fin i × Fin 3) ⊕ Fin r ≃ V := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hV]
    dsimp [r]
    omega)
  let G := S.map e.toEmbedding
  let _ : DecidableRel G.Adj := Classical.decRel _
  let φ : S ≃g G := SimpleGraph.Iso.map e S
  refine ⟨G, ?_, ?_⟩
  · have htri := (triangles i).sum_degrees_eq_twice_card_edges
    simp only [triangles_degree, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul] at htri
    have hM : M.edgeFinset.card = r / 2 := offsetMatching_card (by omega)
    have hS : S.edgeFinset.card = (triangles i).edgeFinset.card + M.edgeFinset.card := by
      simpa only [Fintype.card_sum, SimpleGraph.card_edgeSet] using
        Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := triangles i) (H := M))
    have hG : G.edgeFinset.card = S.edgeFinset.card := φ.card_edgeFinset_eq.symm
    change G.edgeFinset.card = _
    rw [hG, hS, hM]
    dsimp [r]
    omega
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  obtain ⟨a, rfl⟩ := φ.surjective a
  obtain ⟨b, rfl⟩ := φ.surjective b
  obtain ⟨c, rfl⟩ := φ.surjective c
  change (touching G {φ a, φ b, φ c}).card ≤ 3 + i
  have ht := touching_add_internal G hab hac hbc
  have hI := internal_triple_card G hab hac hbc
  have hbound (x : (Fin i × Fin 3) ⊕ Fin r) :
      G.degree (φ x) ≤ x.elim (fun _ => 2) (fun _ => 1) := by
    rw [φ.degree_eq, ← SimpleGraph.ncard_neighborSet]
    cases x with
    | inl x =>
      change (((triangles i).sum M).neighborSet (.inl x)).ncard ≤ 2
      rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
        SimpleGraph.ncard_neighborSet, triangles_degree]
    | inr x =>
      change (((triangles i).sum M).neighborSet (.inr x)).ncard ≤ 1
      rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
        SimpleGraph.ncard_neighborSet]
      exact offsetMatching_degree_le r (r / 2) x
  have hadj {x y : Fin i × Fin 3} (hne : φ (.inl x) ≠ φ (.inl y)) (hs : x.1 = y.1) :
      G.Adj (φ (.inl x)) (φ (.inl y)) := by
    have hd : x.2 ≠ y.2 := fun he => hne (congrArg (fun z => φ (.inl z)) (Prod.ext hs he))
    apply φ.map_rel_iff.mpr
    exact SimpleGraph.sum_adj_inl.mpr (by simp [triangles, SimpleGraph.boxProd_adj, hs, hd])
  have hsame (x y : Fin i) (h : i ≤ 1) : x = y := by
    have := x.isLt
    have := y.isLt
    exact Fin.ext (by omega)
  have hpigeon (x y z : Fin i) : x = y ∨ x = z ∨ y = z := by
    by_contra! hne
    have := x.isLt
    have := y.isLt
    have := z.isLt
    have hxy : x.val ≠ y.val := fun he => hne.1 (Fin.ext he)
    have hxz : x.val ≠ z.val := fun he => hne.2.1 (Fin.ext he)
    have hyz : y.val ≠ z.val := fun he => hne.2.2 (Fin.ext he)
    omega
  have hpos (x : (Fin i × Fin 3) ⊕ Fin r) : x.elim (fun _ => 0 < i) (fun _ => True) := by
    cases x with
    | inl x => exact Nat.zero_lt_of_lt x.1.isLt
    | inr _ => trivial
  have ha := hbound a
  have hb := hbound b
  have hc := hbound c
  have hpa := hpos a
  have hpb := hpos b
  have hpc := hpos c
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  all_goals simp only [Sum.elim_inl, Sum.elim_inr] at ha hb hc hpa hpb hpc
  all_goals try omega
  · by_cases h : i ≤ 1
    · rw [ite_eq_left (hadj hab (hsame _ _ h)), ite_eq_left (hadj hac (hsame _ _ h)),
        ite_eq_left (hadj hbc (hsame _ _ h))] at hI
      omega
    · rcases hpigeon a.1 b.1 c.1 with hs | hs | hs
      · rw [ite_eq_left (hadj hab hs)] at hI
        omega
      · rw [ite_eq_left (hadj hac hs)] at hI
        omega
      · rw [ite_eq_left (hadj hbc hs)] at hI
        omega
  · by_cases h : i ≤ 1
    · rw [ite_eq_left (hadj hab (hsame _ _ h))] at hI
      omega
    · omega
  · by_cases h : i ≤ 1
    · rw [ite_eq_left (hadj hac (hsame _ _ h))] at hI
      omega
    · omega
  · by_cases h : i ≤ 1
    · rw [ite_eq_left (hadj hbc (hsame _ _ h))] at hI
      omega
    · omega

open scoped Classical in
private theorem cycle_witness {q : ℕ} (hq : 3 ≤ q) (hV : Fintype.card V = q) :
    ∃ G : SimpleGraph V, G.edgeFinset.card = q ∧
      ∀ T : Finset V, T.card = 3 → (touching G T).card ≤ 6 := by
  let C := SimpleGraph.cycleGraph q
  let e : Fin q ≃ V := Fintype.equivOfCardEq (by simp [hV])
  let G := C.map e.toEmbedding
  let _ : DecidableRel G.Adj := Classical.decRel _
  let φ : C ≃g G := SimpleGraph.Iso.map e C
  refine ⟨G, ?_, ?_⟩
  · have h := cycle_card (q - 3)
    rw [Nat.sub_add_cancel hq] at h
    exact φ.card_edgeFinset_eq.symm.trans h
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  have hdeg (x : V) : G.degree x = 2 := by
    obtain ⟨x, rfl⟩ := φ.surjective x
    rw [φ.degree_eq]
    exact cycle_degree q hq x
  change (touching G {a, b, c}).card ≤ 6
  have ht := touching_add_internal G hab hac hbc
  rw [hdeg a, hdeg b, hdeg c] at ht
  omega

open scoped Classical in
private theorem touching_mono {G H : SimpleGraph V} (hGH : G ≤ H) (T : Finset V) :
    touching G T ⊆ touching H T := by
  intro z hz
  obtain ⟨v, hv, hzv⟩ := mem_biUnion.mp hz
  have he := G.mem_incidenceFinset.mp hzv
  exact mem_biUnion.mpr ⟨v, hv, H.mem_incidenceFinset.mpr
    ⟨SimpleGraph.edgeSet_mono hGH he.1, he.2⟩⟩

open scoped Classical in
omit [DecidableEq V] in
private theorem trim_residual (G : SimpleGraph V) {m : ℕ} (hm : m ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card = m := by
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hm
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hsub : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [← G.coe_edgeFinset]
    exact Finset.coe_subset.mpr hS
  have he : H.edgeSet = S := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.subset_compl_iff_disjoint_right.mp (hsub.trans G.edgeSet_subset_compl_diagSet)
  refine ⟨H, SimpleGraph.edgeSet_subset_edgeSet.mp (he ▸ hsub), ?_⟩
  rw [← Set.ncard_coe_finset]
  simp only [SimpleGraph.coe_edgeFinset, he, Set.ncard_coe_finset, hcard]

end ResidualWitnesses

private theorem touching_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [dg : DecidableRel G.Adj] [dh : DecidableRel H.Adj]
    (h : G = H) (T : Finset V) : touching G T = touching H T := by
  subst H
  congr 1

open scoped Classical in
private theorem attaining_omissions {n k i : ℕ} (hn : 100 ≤ n)
    (hlo : (3 * n) / 2 < k + 10) (hhi : k + 10 ≤ 2 * n - 4) (hi : i ≤ 3)
    (hfit : i = 3 ∨ k + 7 + i ≤ (3 * n + 3 * i - 3) / 2) :
    ∃ Y : Finset (Edge n), Y.card = k + 7 + i ∧ OmissionFeasible Y 2 k := by
  let a : Fin n := ⟨0, by omega⟩
  let m := k + 7 + i - (n - 1)
  have hm : m + (n - 1) = k + 7 + i := by dsimp [m]; omega
  have hex : ∃ R : SimpleGraph (Leaves a), m ≤ R.edgeFinset.card ∧
      ∀ T : Finset (Leaves a), T.card = 3 → (touching R T).card ≤ 3 + i := by
    by_cases h : i = 3
    · subst i
      obtain ⟨R, hR, hcap⟩ := cycle_witness (by omega : 3 ≤ n - 1) (card_leaves a)
      exact ⟨R, by rw [hR]; omega, hcap⟩
    · obtain ⟨R, hR, hcap⟩ := triangle_matching_witness (show i ≤ 2 by omega)
        (show 3 * i ≤ n - 1 by omega) (card_leaves a)
      refine ⟨R, ?_, hcap⟩
      rw [hR]
      rcases hfit with h' | h'
      · exact (h h').elim
      · omega
  obtain ⟨R, hR, hcap⟩ := hex
  obtain ⟨H, hsub, hH⟩ := trim_residual R hR
  let f : Leaves a ↪ Fin n := Function.Embedding.subtype _
  let G := SimpleGraph.starGraph a ⊔ H.map f
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : Fintype G.edgeSet := G.fintypeEdgeSet
  have ha : G.IsUniversal a := SimpleGraph.starGraph_le_iff.mp le_sup_left
  have hleaf : G.induce ({a} : Set (Fin n))ᶜ = H := by
    ext x y
    change (SimpleGraph.starGraph a ⊔ H.map f).Adj (f x) (f y) ↔ H.Adj x y
    have hx : x.val ≠ a := x.property
    have hy : y.val ≠ a := y.property
    rw [SimpleGraph.sup_adj, SimpleGraph.starGraph_adj, SimpleGraph.map_adj_apply]
    simp only [show f x = x.val from rfl, show f y = y.val from rfl, hx, hy,
      or_self, and_false, false_or]
  have hGcard : G.edgeFinset.card = k + 7 + i := by
    have hdeg := (G.degree_eq_card_sub_one a).mpr ha
    rw [Fintype.card_fin] at hdeg
    have hle := G.degree_le_card_edgeFinset (v := a)
    have h := (G.card_edgeFinset_induce_compl_singleton a).trans
      (G.card_edgeFinset_deleteIncidenceSet a)
    simp only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h hH hle ⊢
    rw [hleaf, hH, hdeg] at h
    omega
  let Y := graphOmissions G
  have hY : Y.card = k + 7 + i := (graphOmissions_card G).trans hGcard
  refine ⟨Y, hY, (omissionFeasible_iff_touching Y).mpr ?_⟩
  intro T hT hactive
  have hround : omittedGraph Y = G := graphOmissions_roundtrip G
  rw [hround] at hactive ⊢
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  have ⟨hxa, hya, hza⟩ := active_triple_avoids_center G ha hxy hxz hyz (by omega)
  let xl : Leaves a := ⟨x, hxa⟩
  let yl : Leaves a := ⟨y, hya⟩
  let zl : Leaves a := ⟨z, hza⟩
  have hxy' : xl ≠ yl := fun h => hxy (congrArg Subtype.val h)
  have hxz' : xl ≠ zl := fun h => hxz (congrArg Subtype.val h)
  have hyz' : yl ≠ zl := fun h => hyz (congrArg Subtype.val h)
  have ht := (leaf_triple_counts G ha hxy' hxz' hyz').2
  rw [touching_congr hleaf {xl, yl, zl}] at ht
  have ht' : (touching G {x, y, z}).card = (touching H {xl, yl, zl}).card + 3 := ht
  have h := (card_le_card (touching_mono hsub {xl, yl, zl})).trans
    (hcap {xl, yl, zl} (by simp [hxy', hxz', hyz']))
  have htouch := ht'.le.trans (Nat.add_le_add_right h 3)
  change (touching G {x, y, z}).card + (k + 1) ≤ Y.card
  omega

private theorem post_subcubic_exact_branch {n k i : ℕ} (hn : 100 ≤ n)
    (hlo : (3 * n) / 2 < k + 10) (hhi : k + 10 ≤ 2 * n - 4) (hi : i ≤ 3)
    (hfail : i = 0 ∨ (3 * n + 3 * i - 6) / 2 < k + 6 + i)
    (hfit : i = 3 ∨ k + 7 + i ≤ (3 * n + 3 * i - 3) / 2) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ MutualShortest X k}
      (n.choose 2 - (k + 7 + i)) := by
  have hchoose : k + 10 ≤ (n - 3).choose 2 := by
    have hsmall := choose_ge_pred (n := n - 5) (by omega)
    rw [show n - 3 = (n - 4) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
      show n - 4 = (n - 5) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    change k + 10 ≤ (n - 5 + 1) + (n - 5 + (n - 5).choose 2)
    omega
  have hbudget : k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n := by
    rw [commonNeighborCount]
    omega
  have htotal := hchoose.trans (Nat.choose_le_choose 2 (show n - 3 ≤ n by omega))
  constructor
  · obtain ⟨Y, hY, hF⟩ := attaining_omissions hn hlo hhi hi hfit
    refine ⟨univ \ Y, ?_, (mutual_shortest_bridge _ hbudget).mpr
      ((tripleFeasible_compl_of_budget hbudget Y).mpr hF)⟩
    rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
  · rintro _ ⟨X, rfl, hX⟩
    by_contra! hlarge
    obtain ⟨Y, hy, hY⟩ := thin_to_omissions_of_budget (m := k + 6 + i) hbudget
      (by omega) X ((mutual_shortest_bridge X hbudget).mp hX) (by omega)
    obtain ⟨hi0, hbound⟩ := omission_capacity hn hlo hhi hi hy hY
    omega

/-- The greatest mutual shortest-path visibility cardinality for the
post-subcubic interval in Cicerone's Problem 1. -/
theorem mutual_post_subcubic_exact (n k : ℕ) (hn : 100 ≤ n)
    (hlo : (3 * n) / 2 < k + 10) (hhi : k + 10 ≤ 2 * n - 4) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ MutualShortest X k}
      (n.choose 2 -
        (if k + 7 ≤ (3 * n - 3) / 2 then k + 7
         else if k + 8 ≤ (3 * n) / 2 then k + 8
         else if k + 9 ≤ (3 * n + 3) / 2 then k + 9
         else k + 10)) := by
  split_ifs <;> first
    | exact post_subcubic_exact_branch (i := 0) hn hlo hhi (by omega) (by omega) (by omega)
    | exact post_subcubic_exact_branch (i := 1) hn hlo hhi (by omega) (by omega) (by omega)
    | exact post_subcubic_exact_branch (i := 2) hn hlo hhi (by omega) (by omega) (by omega)
    | exact post_subcubic_exact_branch (i := 3) hn hlo hhi (by omega) (by omega) (by omega)

open scoped Classical in
private theorem two_center_touch_cap_impossible {n : ℕ} (hn : 100 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.edgeFinset.card = 2 * n - 4)
    (hcap : ActiveTouchCap G 5) : False := by
  by_cases hu : ∃ a, G.IsUniversal a
  · obtain ⟨a, ha⟩ := hu
    let H := G.induce ({a} : Set (Fin n))ᶜ
    have hH : H.edgeFinset.card = n - 3 := by
      change (G.induce ({a} : Set (Fin n))ᶜ).edgeFinset.card = _
      rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet,
        (G.degree_eq_card_sub_one a).mpr ha, Fintype.card_fin, hG]
      omega
    have hcapH : ActiveTouchCap H 2 := by
      intro T hT hI
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
      obtain ⟨hi, ht⟩ := leaf_triple_counts G ha hxy hxz hyz
      have h := hcap {x.val, y.val, z.val}
        (by simp [Subtype.val_injective.ne hxy, Subtype.val_injective.ne hxz,
          Subtype.val_injective.ne hyz]) (by rwa [hi])
      change (touching G {x.val, y.val, z.val}).card =
        (touching H {x, y, z}).card + 3 at ht
      omega
    exact (residual_edge_bounds H (by rw [card_leaves]; omega)
      (by rw [card_leaves, hH]; omega) (by rw [card_leaves, hH]; omega)
      (by decide) hcapH).1 rfl
  push Not at hu
  by_cases hall : ∀ a : Fin n,
      ∃ T : Finset (Fin n), T.card = 3 ∧ a ∈ T ∧ (internal G T).card ≤ 1
  · have hd (a : Fin n) : G.degree a ≤ 5 := by
      obtain ⟨T, hT, ha, hi⟩ := hall a
      exact (degree_le_touching G ha).trans (hcap T hT hi)
    let S : Finset (Fin n) := {v | 1 < G.degree v}
    have hS : 12 < S.card := by
      have h := degree_sum_le_of_degree_le (low := 1) G hd
      change 2 * G.edgeFinset.card ≤ Fintype.card (Fin n) * 1 + (5 - 1) * S.card at h
      rw [Fintype.card_fin, hG] at h
      omega
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨b, hb, hab, _, hnab, _⟩ :=
      exists_outside_neighborhoods G S a a (by have := hd a; omega)
    obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G S a b (by have := hd a; have := hd b; omega)
    have hi : (internal G {a, b, c}).card = 0 := by
      simp [internal_triple_card G hab hac hbc, hnab, hnac, hnbc]
    have ht := touching_add_internal G hab hac hbc
    have h := hcap {a, b, c} (by simp [hab, hac, hbc]) (by omega)
    have hda := (mem_filter.mp ha).2
    have hdb := (mem_filter.mp hb).2
    have hdc := (mem_filter.mp hc).2
    omega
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
  let L : Finset (Fin n) := univ \ {a, b}
  have hL : L.card = n - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab]
  have hout {x : Fin n} (hx : x ∈ L) : a ≠ x ∧ b ≠ x := by
    simpa [L, eq_comm] using hx
  have hdegree (v : Fin n) (hv : ∀ x ∈ L, G.Adj v x) : n - 2 ≤ G.degree v := by
    rw [← hL, ← G.card_neighborFinset_eq_degree]
    exact card_le_card (fun x hx => (G.mem_neighborFinset v x).mpr (hv x hx))
  have hda := hdegree a (fun x hx => (hcross x (hout hx).1 (hout hx).2).1)
  have hdb := hdegree b (fun x hx => (hcross x (hout hx).1 (hout hx).2).2)
  have hd : Disjoint (G.incidenceFinset a) (G.incidenceFinset b) := by
    refine disjoint_left.mpr (fun e hea heb => ?_)
    rw [G.incidenceFinset_eq_filter, mem_filter] at hea heb
    have h := (Sym2.mem_and_mem_iff hab).mp ⟨hea.2, heb.2⟩
    exact hnab (SimpleGraph.mem_edgeFinset.mp (h ▸ hea.1))
  have hsub := union_subset (G.incidenceFinset_subset (v := a))
    (G.incidenceFinset_subset (v := b))
  have hcover : G.incidenceFinset a ∪ G.incidenceFinset b = G.edgeFinset := by
    apply eq_of_subset_of_card_le hsub
    rw [card_union_of_disjoint hd, G.card_incidenceFinset_eq_degree,
      G.card_incidenceFinset_eq_degree, hG]
    omega
  have hnonadj {x y : Fin n} (hx : x ∈ L) (hy : y ∈ L) : ¬G.Adj x y := by
    intro hxy
    have he : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    rw [← hcover, mem_union, G.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter] at he
    simp [Sym2.mem_iff, (hout hx).1, (hout hy).1, (hout hx).2, (hout hy).2] at he
  have hleaf (x : Fin n) (hx : x ∈ L) : 2 ≤ G.degree x := by
    rw [← card_pair hab, ← G.card_neighborFinset_eq_degree]
    have h := hcross x (hout hx).1 (hout hx).2
    exact card_le_card (by simp [insert_subset_iff, h.1.symm, h.2.symm])
  obtain ⟨T, hTL, hT⟩ := exists_subset_card_eq (s := L) (show 3 ≤ L.card by omega)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  have hx := hTL (by simp : x ∈ ({x, y, z} : Finset (Fin n)))
  have hy := hTL (by simp : y ∈ ({x, y, z} : Finset (Fin n)))
  have hz := hTL (by simp : z ∈ ({x, y, z} : Finset (Fin n)))
  have hi : (internal G {x, y, z}).card = 0 := by
    simp [internal_triple_card G hxy hxz hyz, hnonadj hx hy, hnonadj hx hz, hnonadj hy hz]
  have ht := touching_add_internal G hxy hxz hyz
  have h := hcap {x, y, z} (by simp [hxy, hxz, hyz]) (by omega)
  have := hleaf x hx
  have := hleaf y hy
  have := hleaf z hz
  omega

open scoped Classical in
private theorem two_center_omissions {n k : ℕ} (hn : 100 ≤ n) (extra : Bool)
    (hk : k + 7 ≤ 2 * n - 4 + extra.toNat) :
    ∃ Y : Finset (Edge n), Y.card = 2 * n - 4 + extra.toNat ∧ OmissionFeasible Y 2 k := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  let C : Finset (Fin n) := {a, b}
  let L : Finset (Fin n) := univ \ C
  have hC : C.card = 2 := card_pair hab
  have hL : L.card = n - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hC]
  let G := SimpleGraph.fromRel (fun x y : Fin n => x ∈ C ∧ (y ∉ C ∨ extra = true))
  let _ : DecidableRel G.Adj := Classical.decRel _
  have hcross {x y : Fin n} (hx : x ∈ C) (hy : y ∉ C) : G.Adj x y :=
    ⟨fun h => hy (h ▸ hx), Or.inl ⟨hx, Or.inl hy⟩⟩
  have hleaf {x : Fin n} (hx : x ∉ C) : G.neighborFinset x = C := by
    ext y
    rw [G.mem_neighborFinset]
    exact ⟨fun h => (h.2.resolve_left (fun h' => hx h'.1)).1, fun hy => (hcross hy hx).symm⟩
  have hdegL {x : Fin n} (hx : x ∉ C) : G.degree x = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hleaf hx, hC]
  have hdegC {x : Fin n} (hx : x ∈ C) : G.degree x = n - 2 + extra.toNat := by
    let E := if extra then C.erase x else ∅
    have hd : Disjoint L E := by
      apply disjoint_left.mpr
      intro y hy hyE
      have hyC : y ∉ C := (mem_sdiff.mp hy).2
      cases extra <;> simp [E, hyC] at hyE
    have hE : E.card = extra.toNat := by
      cases extra <;> simp [E, card_erase_of_mem hx, hC]
    have hN : G.neighborFinset x = L ∪ E := by
      ext y
      rw [G.mem_neighborFinset]
      by_cases hy : y ∈ C
      · cases extra <;>
          simp [G, SimpleGraph.fromRel_adj, hx, hy, L, E, eq_comm]
      · have h := hcross hx hy
        cases extra <;> simp [h, L, E, hy]
    rw [← G.card_neighborFinset_eq_degree, hN, card_union_of_disjoint hd, hL, hE]
  have hG : G.edgeFinset.card = 2 * n - 4 + extra.toNat := by
    have hs := G.sum_degrees_eq_twice_card_edges
    have hs' : ∑ x, G.degree x = C.card * (n - 2 + extra.toNat) + L.card * 2 := by
      rw [← sum_sdiff (subset_univ C), add_comm]
      change (∑ x ∈ C, G.degree x) + (∑ x ∈ L, G.degree x) = _
      rw [sum_congr rfl (fun _ hx => hdegC hx),
        sum_congr rfl (fun _ hx => hdegL (mem_sdiff.mp hx).2)]
      simp [L]
    rw [hs', hC, hL] at hs
    omega
  let Y := graphOmissions G
  have hY : Y.card = 2 * n - 4 + extra.toNat := (graphOmissions_card G).trans hG
  refine ⟨Y, hY, (omissionFeasible_iff_touching Y).mpr ?_⟩
  intro T hT hactive
  have hround : omittedGraph Y = G := graphOmissions_roundtrip G
  rw [hround] at hactive ⊢
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  change 2 + (internal G {x, y, z}).card ≤ 3 at hactive
  change (touching G {x, y, z}).card + (k + 1) ≤ Y.card
  have hI := internal_triple_card G hxy hxz hyz
  have hnotall : ¬(x ∈ C ∧ y ∈ C ∧ z ∈ C) := by
    intro ⟨hx, hy, hz⟩
    have h := card_le_card (show ({x, y, z} : Finset (Fin n)) ⊆ C by
      simp [insert_subset_iff, hx, hy, hz])
    rw [hT, hC] at h
    omega
  have hleaves : x ∉ C ∧ y ∉ C ∧ z ∉ C := by
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> by_cases hz : z ∈ C
    · exact (hnotall ⟨hx, hy, hz⟩).elim
    · rw [ite_eq_left (hcross hx hz), ite_eq_left (hcross hy hz)] at hI
      omega
    · rw [ite_eq_left (hcross hx hy), ite_eq_left (hcross hz hy).symm] at hI
      omega
    · rw [ite_eq_left (hcross hx hy), ite_eq_left (hcross hx hz)] at hI
      omega
    · rw [ite_eq_left (hcross hy hx).symm, ite_eq_left (hcross hz hx).symm] at hI
      omega
    · rw [ite_eq_left (hcross hy hx).symm, ite_eq_left (hcross hy hz)] at hI
      omega
    · rw [ite_eq_left (hcross hz hx).symm, ite_eq_left (hcross hz hy).symm] at hI
      omega
    · exact ⟨hx, hy, hz⟩
  have ht := touching_add_internal G hxy hxz hyz
  rw [hdegL hleaves.1, hdegL hleaves.2.1, hdegL hleaves.2.2] at ht
  omega

/-- The greatest mutual shortest-path visibility cardinality over the next four
fault counts in Cicerone's Problem 1, attained by two-center omissions. -/
theorem mutual_two_center_exact (n k : ℕ) (hn : 100 ≤ n)
    (hlo : 2 * n - 13 ≤ k) (hhi : k ≤ 2 * n - 10) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ MutualShortest X k}
      (n.choose 2 - (if k ≤ 2 * n - 11 then 2 * n - 4 else 2 * n - 3)) := by
  have hchoose : 2 * n - 3 ≤ commonNeighborCount n := by
    have hsmall := choose_ge_pred (n := n - 5) (by omega)
    rw [commonNeighborCount, show n - 3 = (n - 4) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_one_right, show n - 4 = (n - 5) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_one_right]
    change 2 * n - 3 ≤ (n - 5 + 1) + ((n - 5) + (n - 5).choose 2)
    omega
  have hbudget : k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n := by
    omega
  constructor
  · let extra := decide (2 * n - 11 < k)
    have he : extra.toNat = if k ≤ 2 * n - 11 then 0 else 1 := by
      by_cases h : k ≤ 2 * n - 11
      · simp [extra, h, Nat.not_lt.mpr h]
      · simp [extra, h, Nat.lt_of_not_ge h]
    obtain ⟨Y, hY, hF⟩ := two_center_omissions (k := k) hn extra (by rw [he]; split_ifs <;> omega)
    refine ⟨univ \ Y, ?_, (mutual_shortest_bridge _ hbudget).mpr
      ((tripleFeasible_compl_of_budget hbudget Y).mpr hF)⟩
    rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY, he]
    split_ifs <;> omega
  · rintro _ ⟨X, rfl, hX⟩
    by_cases hk : k ≤ 2 * n - 11
    · rw [ite_eq_left hk]
      have hprev := mutual_post_subcubic_exact n (2 * n - 14) hn (by omega) (by omega)
      have hp : MutualShortest X (2 * n - 14) := by
        intro a b hab hne hna
        obtain ⟨paths, hdist, hout, hdisj⟩ := hX a b hab hne hna
        let f : Fin (2 * n - 14 + 1) ↪ Fin (k + 1) :=
          Fin.castLEEmb (by omega)
        exact ⟨paths ∘ f, fun i => hdist (f i), fun i => hout (f i),
          fun i j hij => hdisj (f i) (f j) (f.injective.ne hij)⟩
      have h := hprev.2 ⟨X, rfl, hp⟩
      repeat' rw [ite_eq_right (by omega)] at h
      omega
    · rw [ite_eq_right hk]
      by_contra! hlarge
      have hm : 2 * n - 4 ≤ n.choose 2 := by
        have h := Nat.choose_le_choose 2 (show n - 3 ≤ n by omega)
        rw [commonNeighborCount] at hchoose
        omega
      obtain ⟨Y, hy, hY⟩ := thin_to_omissions_of_budget (m := 2 * n - 4) hbudget hm X
        ((mutual_shortest_bridge X hbudget).mp hX) (by omega)
      apply two_center_touch_cap_impossible hn (omittedGraph Y) ((omitted_card Y).trans hy)
      intro T hT hi
      have h := (omissionFeasible_iff_touching Y).mp hY T hT (by omega)
      omega

section ExtendedTwoCenter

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
private theorem degree_induce_without_universal {V : Type*} [Fintype V] [DecidableEq V]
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
private theorem triple_counts_induce_without_universal {V : Type*} [Fintype V] [DecidableEq V]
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
private theorem cap_induce_without_universal {V : Type*} [Fintype V] [DecidableEq V]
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
private theorem card_induce_without_universal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a : V} (ha : G.IsUniversal a) :
    (G.induce ({a} : Set V)ᶜ).edgeFinset.card = G.edgeFinset.card - (Fintype.card V - 1) := by
  rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet,
    (G.degree_eq_card_sub_one a).mpr ha]

open scoped Classical in
private theorem cap_eight_impossible_of_two_universal {n : ℕ} (hn : 100 ≤ n)
    (G : SimpleGraph (Fin n)) {a : Fin n} (ha : G.IsUniversal a)
    {b : Leaves a} (hb : (G.induce ({a} : Set (Fin n))ᶜ).IsUniversal b)
    (hlo : 2 * n ≤ G.edgeFinset.card)
    (hhi : G.edgeFinset.card ≤ 2 * n - 3 + (n - 2) / 2)
    (hcap : ActiveTouchCap G 8) : False := by
  let H := G.induce ({a} : Set (Fin n))ᶜ
  let R := H.induce ({b} : Set (Leaves a))ᶜ
  have hH : H.edgeFinset.card = G.edgeFinset.card - (n - 1) := by
    rw [card_induce_without_universal G ha, Fintype.card_fin]
  have hR : R.edgeFinset.card = H.edgeFinset.card - (n - 2) := by
    have h := card_induce_without_universal H hb
    rw [card_leaves] at h
    simp only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h ⊢
    omega
  have horder : Fintype.card (↥(({b} : Set (Leaves a))ᶜ)) = n - 2 := by
    rw [Fintype.card_compl_set, Fintype.card_unique (α := ↥({b} : Set (Leaves a))), card_leaves]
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
      exact cap_five_impossible_of_dense_no_universal H (by rw [card_leaves]; omega)
        (by rw [card_leaves, hH]; omega) (by rw [card_leaves, hH]; omega)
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
  let b' : Leaves a := ⟨b, hab.symm⟩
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
    let S := SimpleGraph.starGraph v
    have h := S.card_incidenceFinset_eq_degree (v := v)
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin] at h
    have hinc : S.incidenceFinset v = S.edgeFinset := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp [S, SimpleGraph.incidenceFinset_eq_filter, Sym2.mem_iff, eq_comm (a := v)]
    rw [hinc] at h
    exact h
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

end ExtendedTwoCenter

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
