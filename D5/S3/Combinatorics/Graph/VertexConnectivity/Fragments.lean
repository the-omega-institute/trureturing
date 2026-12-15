/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/Fragments
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: Minimum vertex separators and the intersection properties of their smallest sides. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.Model
import D5.S3.Combinatorics.Graph.Brooks.Cuts

/-!
# Fragments of minimum vertex separators

The fragment and atom arguments follow Lemmas 12–14 and Corollary 15 of
Nino Bašić and Primož Potočnik, *Connectivity of graphs with two edge orbits*,
[arXiv:2612.18646v1](https://arxiv.org/abs/2612.18646v1). Lemma 13 cites Jackson and
Jordán, Proposition 2.2, for boundary submodularity. For the atom results the paper
cites Watkins, Theorem 1 and Lemma 3.5, and Mader, Satz 1 and Korollar 1, with
Mader's 1970 Lemma 1 as a parallel reference.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (Separates vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- Vertices in a set or adjacent to it. -/
def closure (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A ∪ univ.filter (fun v => ∃ a ∈ A, G.Adj a v)

/-- The external vertex boundary. -/
def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  closure G A \ A

/-- Vertices on the opposite side after deletion of the external boundary. -/
def opposite (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  univ \ closure G A

@[simp] theorem mem_closure {A : Finset V} {v : V} :
    v ∈ closure G A ↔ v ∈ A ∨ ∃ a ∈ A, G.Adj a v := by
  simp [closure]

@[simp] theorem mem_boundary {A : Finset V} {v : V} :
    v ∈ boundary G A ↔ v ∉ A ∧ ∃ a ∈ A, G.Adj a v := by
  simp only [boundary, mem_sdiff, mem_closure]
  tauto

@[simp] theorem mem_opposite {A : Finset V} {v : V} :
    v ∈ opposite G A ↔ v ∉ closure G A := by
  simp [opposite]

private theorem subset_closure (A : Finset V) : A ⊆ closure G A :=
  fun _ hv => mem_closure.mpr (Or.inl hv)

private theorem boundary_card_add (A : Finset V) :
    (boundary G A).card + A.card = (closure G A).card :=
  card_sdiff_add_card_eq_card (subset_closure A)

private theorem closure_union (A B : Finset V) :
    closure G (A ∪ B) = closure G A ∪ closure G B := by
  ext v
  simp only [mem_closure, mem_union]
  constructor
  · rintro (h | ⟨a, ha | ha, hav⟩)
    · exact h.imp Or.inl Or.inl
    · exact Or.inl (Or.inr ⟨a, ha, hav⟩)
    · exact Or.inr (Or.inr ⟨a, ha, hav⟩)
  · rintro ((ha | ⟨a, ha, hav⟩) | (hb | ⟨a, hb, hav⟩))
    · exact Or.inl (Or.inl ha)
    · exact Or.inr ⟨a, Or.inl ha, hav⟩
    · exact Or.inl (Or.inr hb)
    · exact Or.inr ⟨a, Or.inr hb, hav⟩

/-- The cardinality of the external vertex boundary is submodular. -/
theorem boundary_submodular (A B : Finset V) :
    (boundary G (A ∩ B)).card + (boundary G (A ∪ B)).card ≤
      (boundary G A).card + (boundary G B).card := by
  have hi : closure G (A ∩ B) ⊆ closure G A ∩ closure G B := by
    intro v hv
    rw [mem_closure] at hv
    rcases hv with hv | ⟨a, ha, hav⟩
    · exact mem_inter.mpr ((mem_inter.mp hv).imp
        (fun h => mem_closure.mpr (Or.inl h)) (fun h => mem_closure.mpr (Or.inl h)))
    · exact mem_inter.mpr ⟨mem_closure.mpr (Or.inr ⟨a, (mem_inter.mp ha).1, hav⟩),
        mem_closure.mpr (Or.inr ⟨a, (mem_inter.mp ha).2, hav⟩)⟩
  have h₁ := card_le_card hi
  have h₂ := card_union_add_card_inter (closure G A) (closure G B)
  have h₃ := card_union_add_card_inter A B
  have h₄ := boundary_card_add (G := G) A
  have h₅ := boundary_card_add (G := G) B
  have h₆ := boundary_card_add (G := G) (A ∩ B)
  have h₇ := boundary_card_add (G := G) (A ∪ B)
  rw [closure_union] at h₇
  omega

omit [DecidableRel G.Adj] in
private theorem connectivity_le_separator {C : Finset V} (hC : Separates G C) :
    vertexConnectivity G ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

private theorem exists_minimum_separator (G : SimpleGraph V) :
    ∃ C : Finset V, C.card = vertexConnectivity G ∧ Separates G C :=
  Nat.sInf_mem (s := {k | ∃ C : Finset V, C.card = k ∧ Separates G C})
    ⟨(univ : Finset V).card, univ, rfl, Or.inl (by simp)⟩

/-- A nonempty side with a nonempty opposite side yields a vertex separator. -/
theorem boundary_separates {A : Finset V} (hA : A.Nonempty)
    (hB : (opposite G A).Nonempty) : Separates G (boundary G A) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have ha' : a ∉ boundary G A := fun h => (mem_boundary.mp h).1 ha
  have hb' : b ∉ boundary G A := fun h => mem_opposite.mp hb (mem_sdiff.mp h).1
  refine Or.inr (fun h => ?_)
  obtain ⟨p⟩ := h ⟨a, ha'⟩ ⟨b, hb'⟩
  let H := G.induce {v | v ∉ boundary G A}
  have hwalk := BrooksSubcubic.mem_of_walk_closed H {x | x.val ∈ A} ?_ p ha
  · exact mem_opposite.mp hb (subset_closure A hwalk)
  · intro x hx y hxy
    by_contra hy
    exact y.property (mem_boundary.mpr ⟨hy, x.val, hx, hxy⟩)

/-- A side of a minimum vertex separator with nonempty sides. -/
def IsFragment (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  A.Nonempty ∧ (opposite G A).Nonempty ∧ (boundary G A).card = vertexConnectivity G

/-- A minimum-cardinality fragment. -/
def IsAtom (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  IsFragment G A ∧ ∀ B, IsFragment G B → A.card ≤ B.card

/-- When the vertex connectivity is less than the common degree, a genuine fragment exists. -/
theorem exists_atom_of_vertexConnectivity_lt_degree {d : ℕ}
    (hreg : ∀ v, G.degree v = d) (hne : Nonempty V)
    (hlt : vertexConnectivity G < d) : ∃ A, IsAtom G A := by
  classical
  obtain ⟨C, hC, hsep⟩ := exists_minimum_separator G
  have hdis : ¬ (G.induce {v | v ∉ C}).Preconnected := by
    rcases hsep with hsmall | hdis
    · obtain ⟨v⟩ := hne
      have hd := card_le_card (show G.neighborFinset v ⊆ univ.erase v by
        intro x hx
        exact mem_erase.mpr ⟨G.ne_of_adj ((G.mem_neighborFinset v x).mp hx).symm, mem_univ _⟩)
      rw [card_erase_of_mem (mem_univ _), card_univ, card_neighborFinset_eq_degree, hreg] at hd
      have hsize := card_sdiff_add_card_eq_card (subset_univ C)
      rw [card_univ] at hsize
      omega
    · exact hdis
  have hpair : ∃ a b : {v : V // v ∉ C}, ¬ (G.induce {v | v ∉ C}).Reachable a b := by
    change ¬ (∀ a b : {v : V // v ∉ C}, (G.induce {v | v ∉ C}).Reachable a b) at hdis
    push Not at hdis
    exact hdis
  obtain ⟨a, b, hab⟩ := hpair
  let A : Finset V := univ.filter fun v =>
    ∃ hv : v ∉ C, (G.induce {v | v ∉ C}).Reachable a ⟨v, hv⟩
  have hmem (v : V) : v ∈ A ↔
      ∃ hv : v ∉ C, (G.induce {v | v ∉ C}).Reachable a ⟨v, hv⟩ := by
    simp [A]
  have hsub : boundary G A ⊆ C := by
    intro v hv
    obtain ⟨hvA, u, hu, huv⟩ := mem_boundary.mp hv
    by_contra hvC
    obtain ⟨huC, hau⟩ := (hmem u).mp hu
    exact hvA ((hmem v).mpr ⟨hvC, hau.trans
      (show (G.induce {v | v ∉ C}).Adj ⟨u, huC⟩ ⟨v, hvC⟩ from huv).reachable⟩)
  have hA : A.Nonempty := ⟨a.val, (hmem _).mpr ⟨a.property, Reachable.rfl⟩⟩
  have hB : (opposite G A).Nonempty := by
    refine ⟨b.val, mem_opposite.mpr ?_⟩
    intro hb
    by_cases hba : b.val ∈ A
    · obtain ⟨_, hr⟩ := (hmem _).mp hba
      exact hab hr
    · exact b.property (hsub (mem_sdiff.mpr ⟨hb, hba⟩))
  have hex : ∃ A, IsFragment G A := ⟨A, hA, hB, le_antisymm
    (hC ▸ card_le_card hsub) (connectivity_le_separator (boundary_separates hA hB))⟩
  have hex' : ∃ n : ℕ, ∃ A, A.card = n ∧ IsFragment G A := by
    obtain ⟨B, hB⟩ := hex
    exact ⟨B.card, B, rfl, hB⟩
  obtain ⟨B, hB, hfrag⟩ := Nat.find_spec hex'
  exact ⟨B, hfrag, fun C hC => hB.symm ▸ Nat.find_min' hex' ⟨C, rfl, hC⟩⟩

/-- The opposite side of a minimum separator has the same external boundary. -/
theorem IsFragment.opposite_fragment {A : Finset V} (hA : IsFragment G A) :
    IsFragment G (opposite G A) ∧ boundary G (opposite G A) = boundary G A := by
  have hfar : ∀ a ∈ A, a ∈ opposite G (opposite G A) := by
    intro a ha
    refine mem_opposite.mpr ?_
    rintro hc
    rcases mem_closure.mp hc with ho | ⟨b, hb, hba⟩
    · exact mem_opposite.mp ho (subset_closure A ha)
    · exact mem_opposite.mp hb (mem_closure.mpr (Or.inr ⟨a, ha, hba.symm⟩))
  have hs : boundary G (opposite G A) ⊆ boundary G A := by
    intro v hv
    obtain ⟨hv', b, hb, hbv⟩ := mem_boundary.mp hv
    exact mem_sdiff.mpr ⟨by by_contra hn; exact hv' (mem_opposite.mpr hn), fun h => mem_opposite.mp (hfar v h)
      (mem_closure.mpr (Or.inr ⟨b, hb, hbv⟩))⟩
  have hnon : (opposite G (opposite G A)).Nonempty := by
    obtain ⟨a, ha⟩ := hA.1
    exact ⟨a, hfar a ha⟩
  have hl := connectivity_le_separator (boundary_separates hA.2.1 hnon)
  have heq := eq_of_subset_of_card_le hs (hA.2.2.symm ▸ hl)
  exact ⟨⟨hA.2.1, hnon, heq ▸ hA.2.2⟩, heq⟩

/-- An atom that meets a fragment is contained in it. -/
theorem IsAtom.subset_of_inter_nonempty {A F : Finset V} (hA : IsAtom G A)
    (hF : IsFragment G F) (hi : (A ∩ F).Nonempty) : A ⊆ F := by
  have hiFar : (opposite G (A ∩ F)).Nonempty := by
    obtain ⟨v, hv⟩ := hF.2.1
    refine ⟨v, mem_opposite.mpr ?_⟩
    intro hh
    exact mem_opposite.mp hv (mem_closure.mpr ((mem_closure.mp hh).imp
      (fun h => (mem_inter.mp h).2) (fun ⟨a, ha, hav⟩ => ⟨a, (mem_inter.mp ha).2, hav⟩)))
  have hiBound := connectivity_le_separator (boundary_separates hi hiFar)
  have hsubmod := boundary_submodular (G := G) A F
  rw [hA.1.2.2, hF.2.2] at hsubmod
  have hf : (opposite G (A ∪ F)).Nonempty := by
    by_contra hn
    have hc : closure G (A ∪ F) = univ := by
      apply eq_univ_of_forall
      intro v
      by_contra hsv
      exact hn ⟨v, mem_opposite.mpr hsv⟩
    have h₁ := boundary_card_add (G := G) F
    have h₂ := boundary_card_add (G := G) (A ∪ F)
    have h₃ := card_sdiff_add_card_eq_card (subset_univ (closure G F))
    have h₄ := card_union_add_card_inter A F
    have h₅ := hA.2 _ hF.opposite_fragment.1
    have h₆ := card_pos.mpr hi
    rw [hc] at h₂
    rw [hF.2.2] at h₁
    change (opposite G F).card + (closure G F).card = univ.card at h₃
    omega
  have huBound := connectivity_le_separator
    (boundary_separates (hA.1.1.mono subset_union_left) hf)
  have he : (boundary G (A ∩ F)).card = vertexConnectivity G := by omega
  have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := F))
    (hA.2 _ ⟨hi, hiFar, he⟩)
  exact eq ▸ inter_subset_right

/-- Distinct atoms are disjoint. -/
theorem IsAtom.eq_of_inter_nonempty {A B : Finset V} (hA : IsAtom G A)
    (hB : IsAtom G B) (hi : (A ∩ B).Nonempty) : A = B :=
  eq_of_subset_of_card_le (hA.subset_of_inter_nonempty hB.1 hi) (hB.2 A hA.1)

/-- An atom meeting the boundary of a fragment lies entirely in that boundary. -/
theorem IsAtom.subset_boundary_of_mem {A F : Finset V} (hA : IsAtom G A)
    (hF : IsFragment G F) {v : V} (hvA : v ∈ A) (hvF : v ∈ boundary G F) :
    A ⊆ boundary G F := by
  intro u hu
  have huF : u ∉ F := fun h =>
    (mem_boundary.mp hvF).1 (hA.subset_of_inter_nonempty hF ⟨u, mem_inter.mpr ⟨hu, h⟩⟩ hvA)
  have huO : u ∉ opposite G F := fun h =>
    (mem_opposite.mp (hA.subset_of_inter_nonempty hF.opposite_fragment.1
      ⟨u, mem_inter.mpr ⟨hu, h⟩⟩ hvA)) (mem_sdiff.mp hvF).1
  exact mem_sdiff.mpr ⟨by by_contra hn; exact huO (mem_opposite.mpr hn), huF⟩

private theorem closure_map (f : G ≃g G) (A : Finset V) :
    closure G (A.map f.toEquiv.toEmbedding) = (closure G A).map f.toEquiv.toEmbedding := by
  ext v
  obtain ⟨w, rfl⟩ := f.surjective v
  rw [mem_closure]
  simp only [mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨u, hu, huv⟩ | ⟨a, ⟨u, hu, hua⟩, hav⟩)
    · exact ⟨u, mem_closure.mpr (Or.inl hu), huv⟩
    · subst a
      exact ⟨w, mem_closure.mpr (Or.inr ⟨u, hu, f.map_adj_iff.mp hav⟩), rfl⟩
  · rintro ⟨u, hu, huw⟩
    have eq : u = w := f.injective huw
    subst u
    rcases mem_closure.mp hu with hw | ⟨a, ha, haw⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨f a, ⟨a, ha, rfl⟩, f.map_adj_iff.mpr haw⟩

private theorem fragment_map (f : G ≃g G) {A : Finset V} (hA : IsFragment G A) :
    IsFragment G (A.map f.toEquiv.toEmbedding) := by
  refine ⟨hA.1.map, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hA.2.1
    refine ⟨f v, mem_opposite.mpr ?_⟩
    rw [closure_map]
    intro hf
    obtain ⟨u, hu, he⟩ := mem_map.mp hf
    exact mem_opposite.mp hv (f.injective he ▸ hu)
  · rw [boundary, closure_map, ← Finset.map_sdiff, card_map]
    exact hA.2.2

/-- The full graph automorphism group permutes the atoms. -/
theorem IsAtom.map {A : Finset V} (hA : IsAtom G A) (f : G ≃g G) :
    IsAtom G (A.map f.toEquiv.toEmbedding) := by
  refine ⟨fragment_map f hA.1, ?_⟩
  intro B hB
  simpa only [card_map] using hA.2 _ (fragment_map f.symm hB)

end D5.S3.Combinatorics.Graph.VertexConnectivity
