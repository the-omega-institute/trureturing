/- GID: D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique]
   utility: none
   digest: A degree-two path replacement lowers independent vertex-edge domination by one. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Minimal
public import Mathlib.Data.Finset.Card

/-! Local replacement on a thirteen-vertex path in an efficiently dominated graph. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.VertexEdgePathReplacement

universe u

variable {V : Type u}

/-- Membership in the closed neighborhood of a vertex. -/
def InClosed (G : SimpleGraph V) (v d : V) : Prop :=
  d = v ∨ G.Adj v d

/-- Every vertex has exactly one selected vertex in its closed neighborhood. -/
def EfficientDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, ∃! d, d ∈ D ∧ InClosed G v d

/-- Every edge has a selected vertex in the closed neighborhood of at least one endpoint. -/
def VEDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → ∃ d ∈ D, InClosed G x d ∨ InClosed G y d

/-- Independence and inclusion-minimal vertex-edge domination. -/
def MinimalIndependentVE (G : SimpleGraph V) (D : Finset V) : Prop :=
  G.IsIndepSet (D : Set V) ∧ Minimal (VEDominating G) D

/-- All inclusion-minimal independent vertex-edge dominating sets have equal cardinality. -/
def WellVECovered (G : SimpleGraph V) : Prop :=
  ∀ D E, MinimalIndependentVE G D → MinimalIndependentVE G E → D.card = E.card

/-- Consecutive positions are adjacent, and only those neighbors occur at internal positions. -/
def IsDegreeTwoPath (G : SimpleGraph V) (p : Fin 13 ↪ V) : Prop :=
  (∀ i j : Fin 13, i.val + 1 = j.val → G.Adj (p i) (p j)) ∧
  ∀ (i : Fin 13) (x : V), 0 < i.val → i.val < 12 → G.Adj (p i) x →
    ∃ j : Fin 13, x = p j ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val)

/-- Delete the three middle selections and add positions four and eight. -/
noncomputable def replacement (D : Finset V) (p : Fin 13 ↪ V) : Finset V := by
  classical
  exact (D \ ({3, 6, 9} : Finset (Fin 13)).map p) ∪ ({4, 8} : Finset (Fin 13)).map p

private theorem efficient_independent {G : SimpleGraph V} {D : Finset V}
    (hD : EfficientDominating G D) : G.IsIndepSet (D : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro x hx y hy hxy h
  obtain ⟨d, _, unique⟩ := hD x
  exact hxy ((unique x ⟨hx, Or.inl rfl⟩).trans (unique y ⟨hy, Or.inr h⟩).symm)

/-- The prescribed replacement stays independent, covers every edge, and has one fewer vertex. -/
theorem replacement_independent_ve_dominating {G : SimpleGraph V} {D : Finset V}
    {p : Fin 13 ↪ V} (hD : EfficientDominating G D) (hp : IsDegreeTwoPath G p)
    (hselected : ∀ i : Fin 13, p i ∈ D ↔ i ∈ ({0, 3, 6, 9, 12} : Finset (Fin 13))) :
    G.IsIndepSet (replacement D p : Set V) ∧ VEDominating G (replacement D p) ∧
      (replacement D p).card = D.card - 1 := by
  classical
  let removed : Finset (Fin 13) := {3, 6, 9}
  let added : Finset (Fin 13) := {4, 8}
  let selected : Finset (Fin 13) := {0, 3, 6, 9, 12}
  let after : Finset (Fin 13) := {0, 4, 8, 12}
  let uncovered : Finset (Fin 13) := {2, 6, 10}
  have mem_path (i : Fin 13) :
      p i ∈ replacement D p ↔ (i ∈ selected ∧ i ∉ removed) ∨ i ∈ added := by
    simp only [replacement, Finset.mem_union, Finset.mem_sdiff, Finset.mem_map', hselected]
    rfl
  have mem_after (i : Fin 13) : p i ∈ replacement D p ↔ i ∈ after :=
    (mem_path i).trans ((show ∀ j : Fin 13,
      ((j ∈ selected ∧ j ∉ removed) ∨ j ∈ added) ↔ j ∈ after by decide) i)
  have add_internal : ∀ i ∈ added, 0 < i.val ∧ i.val < 12 := by decide
  have add_separated : ∀ i ∈ added, ∀ j ∈ after,
      ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := by decide
  have no_added_neighbor {x y : V} (hx : x ∈ added.map p)
      (hy : y ∈ replacement D p) : ¬ G.Adj x y := by
    intro hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, rfl, hj⟩ := hp.2 i y (add_internal i hi).1 (add_internal i hi).2
      hxy
    exact add_separated i hi j ((mem_after j).mp hy) hj
  have hind : G.IsIndepSet (replacement D p : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hxy h
    change x ∈ replacement D p at hx
    change y ∈ replacement D p at hy
    rcases Finset.mem_union.mp hx with hx' | hx'
    · rcases Finset.mem_union.mp hy with hy' | hy'
      · exact ((SimpleGraph.isIndepSet_iff G).mp (efficient_independent hD))
          (Finset.mem_sdiff.mp hx').1 (Finset.mem_sdiff.mp hy').1 hxy h
      · exact no_added_neighbor hy' hx h.symm
    · exact no_added_neighbor hx' hy h
  have path_cover : ∀ i : Fin 13, i ∉ uncovered →
      ∃ j ∈ after, j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by decide
  have removed_internal : ∀ i ∈ removed, 0 < i.val ∧ i.val < 12 := by decide
  -- A vertex losing its unique original witness is on the path.
  have must_be_uncovered (x : V)
      (hx : ¬ ∃ d ∈ replacement D p, InClosed G x d) :
      ∃ i ∈ uncovered, x = p i := by
    obtain ⟨d, ⟨hd, hxd⟩, _⟩ := hD x
    have hremoved : d ∈ removed.map p := by
      by_contra hn
      exact hx ⟨d, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd, hn⟩), hxd⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hremoved
    obtain ⟨j, rfl⟩ : ∃ j : Fin 13, x = p j := by
      rcases hxd with he | ha
      · exact ⟨i, he.symm⟩
      · obtain ⟨j, hj, _⟩ := hp.2 i x (removed_internal i hi).1
          (removed_internal i hi).2 ha.symm
        exact ⟨j, hj⟩
    refine ⟨j, ?_, rfl⟩
    by_contra hj
    obtain ⟨k, hk, he | ha | ha⟩ := path_cover j hj
    · exact hx ⟨p k, (mem_after k).mpr hk, Or.inl (congrArg p he)⟩
    · exact hx ⟨p k, (mem_after k).mpr hk, Or.inr (hp.1 j k ha)⟩
    · exact hx ⟨p k, (mem_after k).mpr hk, Or.inr (hp.1 k j ha).symm⟩
  have uncovered_internal : ∀ i ∈ uncovered, 0 < i.val ∧ i.val < 12 := by decide
  have uncovered_separated : ∀ i ∈ uncovered, ∀ j ∈ uncovered,
      ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := by decide
  have hcover : VEDominating G (replacement D p) := by
    intro x y hxy
    by_contra h
    have hx : ¬ ∃ d ∈ replacement D p, InClosed G x d :=
      fun ⟨d, hd, hx⟩ => h ⟨d, hd, Or.inl hx⟩
    have hy : ¬ ∃ d ∈ replacement D p, InClosed G y d :=
      fun ⟨d, hd, hy⟩ => h ⟨d, hd, Or.inr hy⟩
    obtain ⟨i, hi, rfl⟩ := must_be_uncovered x hx
    obtain ⟨j, hj, rfl⟩ := must_be_uncovered y hy
    obtain ⟨k, he, hk⟩ := hp.2 i (p j) (uncovered_internal i hi).1
      (uncovered_internal i hi).2 hxy
    exact uncovered_separated i hi j hj (p.injective he ▸ hk)
  refine ⟨hind, hcover, ?_⟩
  have hsubset : removed.map p ⊆ D := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact (hselected i).mpr ((show removed ⊆ selected by decide) hi)
  have hd : Disjoint (D \ removed.map p) (added.map p) := by
    rw [Finset.disjoint_left]
    intro x hxD hxA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxA
    exact (show ∀ j ∈ added, j ∉ selected by decide) i hi
      ((hselected i).mp (Finset.mem_sdiff.mp hxD).1)
  have hremovedCard : (removed.map p).card = 3 := (Finset.card_map p).trans (by decide)
  have haddedCard : (added.map p).card = 2 := (Finset.card_map p).trans (by decide)
  have hcard := Finset.card_sdiff_add_card_eq_card hsubset
  change ((D \ removed.map p) ∪ added.map p).card = D.card - 1
  rw [Finset.card_union_of_disjoint hd, haddedCard]
  rw [hremovedCard] at hcard
  omega

private theorem efficient_minimal_independent {G : SimpleGraph V} {D : Finset V}
    (hD : EfficientDominating G D) (hincident : ∀ x ∈ D, ∃ y, G.Adj x y) :
    MinimalIndependentVE G D := by
  refine ⟨efficient_independent hD, ?_, ?_⟩
  · intro x y _
    obtain ⟨d, ⟨hd, hxd⟩, _⟩ := hD x
    exact ⟨d, hd, Or.inl hxd⟩
  · intro E hE hED d hd
    obtain ⟨y, hy⟩ := hincident d hd
    obtain ⟨w, hw, hwclosed⟩ := hE hy
    -- The incident edge has d as its sole witness in D.
    have unique (v : V) (hvd : InClosed G v d) (hvw : InClosed G v w) : w = d := by
      obtain ⟨z, _, hz⟩ := hD v
      exact (hz w ⟨hED hw, hvw⟩).trans (hz d ⟨hd, hvd⟩).symm
    have he : w = d := hwclosed.elim (unique d (Or.inl rfl)) (unique y (Or.inr hy.symm))
    exact he ▸ hw

/-- If each original selection has an incident edge, the graph is not well-ve-covered. -/
theorem not_wellVECovered_of_degreeTwoPath {G : SimpleGraph V} {D : Finset V}
    {p : Fin 13 ↪ V} (hD : EfficientDominating G D) (hp : IsDegreeTwoPath G p)
    (hselected : ∀ i : Fin 13, p i ∈ D ↔ i ∈ ({0, 3, 6, 9, 12} : Finset (Fin 13)))
    (hincident : ∀ x ∈ D, ∃ y, G.Adj x y) : ¬ WellVECovered G := by
  intro hwell
  obtain ⟨hind, hcover, hcard⟩ := replacement_independent_ve_dominating hD hp hselected
  obtain ⟨E, hER, hE⟩ := exists_minimal_le_of_wellFoundedLT
    (VEDominating G) (replacement D p) hcover
  have hindE : G.IsIndepSet (E : Set V) := by
    rw [SimpleGraph.isIndepSet_iff] at hind ⊢
    exact fun _ hx _ hy => hind (hER hx) (hER hy)
  have heq := hwell D E (efficient_minimal_independent hD hincident) ⟨hindE, hE⟩
  have hle := Finset.card_le_card hER
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨p 0, (hselected 0).mpr (by decide)⟩
  omega

end D5.S3.Combinatorics.Graph.Domination.VertexEdgePathReplacement
