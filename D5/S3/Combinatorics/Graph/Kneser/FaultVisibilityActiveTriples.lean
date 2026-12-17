/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityActiveTriples
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityActiveTriples
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Active triples and transport through universal vertex deletion. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityInterval
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Omega original.

An active triple spans at most one edge. Deleting a universal vertex
preserves the internal edge count and reduces the touching count of every
surviving triple by three.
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
