/- GID: D5/S3/Topology/StableCategory/SharedEdgeTripleCut
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/SharedEdgeTripleCut
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two triples of three-vertex centres sharing edges force five centres through a vertex or a single-ridge cut. -/

module

public import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

public section

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.SharedEdgeTripleCut

private theorem card_inter_lt_of_ne_of_card_eq {α : Type*} [DecidableEq α]
    {s t : Finset α} (hne : s ≠ t) (hcard : s.card = t.card) :
    (s ∩ t).card < s.card := by
  apply lt_of_not_ge
  intro h
  have hs : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h
  have ht : s ∩ t = t :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hcard.symm.le.trans h)
  exact hne (hs.symm.trans ht)

/-- If two distinct triples of six distinct triangle centres each have a common
edge, at least five centres contain one vertex or the triples partition the centres
and every overlap from the first triple to the second has ridge `e ∪ f`.
The cut hypothesis supplies an actual overlap across every nontrivial index cut. -/
theorem exists_common_vertex_or_single_ridge_of_shared_edge_triples
    {V : Type*} [DecidableEq V] (centre : Fin 6 → Finset V)
    (cardCentre : ∀ i, (centre i).card = 3) (distinctCentres : Function.Injective centre)
    (adj : Fin 6 → Fin 6 → Prop)
    (cut : ∀ S : Finset (Fin 6), S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, adj i j)
    (adjacentCard : ∀ i j, adj i j → (centre i ∪ centre j).card = 4)
    {I J : Finset (Fin 6)} (cardI : I.card = 3) (cardJ : J.card = 3) (distinct : I ≠ J)
    {e f : Finset V} (cardE : e.card = 2) (cardF : f.card = 2)
    (containsI : ∀ i ∈ I, e ⊆ centre i) (containsJ : ∀ j ∈ J, f ⊆ centre j) :
    (∃ v : V, 5 ≤ (Finset.univ.filter fun i => v ∈ centre i).card) ∨
      (Disjoint I J ∧ I ∪ J = Finset.univ ∧ Disjoint e f ∧
        (∃ i ∈ I, ∃ j ∈ J, adj i j) ∧
        ∀ i ∈ I, ∀ j ∈ J, adj i j → centre i ∪ centre j = e ∪ f) := by
  have nonemptyI : I.Nonempty := Finset.card_pos.mp (by rw [cardI]; decide)
  by_cases disjointEdges : Disjoint e f
  · right
    have ridgeCard : (e ∪ f).card = 4 := by
      rw [Finset.card_union_of_disjoint disjointEdges, cardE, cardF]
    have disjointGroups : Disjoint I J := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have bound := Finset.card_le_card (Finset.union_subset (containsI i hi) (containsJ i hj))
      rw [ridgeCard, cardCentre i] at bound
      omega
    have covers : I ∪ J = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint disjointGroups, cardI, cardJ, Fintype.card_fin]
    have properI : I ≠ Finset.univ := by
      intro h
      rw [h, Finset.card_univ, Fintype.card_fin] at cardI
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := cut I nonemptyI properI
    have hjUnion : j ∈ I ∪ J := by simpa only [covers] using Finset.mem_univ j
    have hjJ : j ∈ J := (Finset.mem_union.mp hjUnion).resolve_left hj
    refine ⟨disjointGroups, covers, disjointEdges, ⟨i, hi, j, hjJ, hij⟩, ?_⟩
    intro a ha b hb hab
    exact (Finset.eq_of_subset_of_card_le
      (Finset.union_subset_union (containsI a ha) (containsJ b hb))
      (by rw [ridgeCard, adjacentCard a b hab])).symm
  · left
    by_cases manyCentres : 5 ≤ (I ∪ J).card
    · obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp disjointEdges
      refine ⟨v, manyCentres.trans (Finset.card_le_card ?_)⟩
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rcases Finset.mem_union.mp hi with hi | hi
      · exact containsI i hi hve
      · exact containsJ i hi hvf
    · -- The two shared centres force the two edges to coincide.
      have count : (I ∪ J).card + (I ∩ J).card = 6 := by
        rw [Finset.card_union_add_card_inter, cardI, cardJ]
      have inter_lt : (I ∩ J).card < 3 := by
        simpa only [cardI] using card_inter_lt_of_ne_of_card_eq distinct (cardI.trans cardJ.symm)
      have unionCard : (I ∪ J).card = 4 := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
        (show 1 < (I ∩ J).card by omega)
      have edgesInBoth : e ∪ f ⊆ centre a ∩ centre b := by
        apply Finset.subset_inter
        · exact Finset.union_subset (containsI a (Finset.mem_inter.mp ha).1)
            (containsJ a (Finset.mem_inter.mp ha).2)
        · exact Finset.union_subset (containsI b (Finset.mem_inter.mp hb).1)
            (containsJ b (Finset.mem_inter.mp hb).2)
      have centreInter_lt : (centre a ∩ centre b).card < 3 := by
        simpa only [cardCentre a] using
          card_inter_lt_of_ne_of_card_eq (fun h => hab (distinctCentres h))
            ((cardCentre a).trans (cardCentre b).symm)
      have edgesBound := Finset.card_le_card edgesInBoth
      have eEqUnion : e = e ∪ f :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have fEqUnion : f = e ∪ f :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      have sameEdge : e = f := eEqUnion.trans fEqUnion.symm
      have containsUnion : ∀ i ∈ I ∪ J, e ⊆ centre i := by
        intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact containsI i hi
        · rw [sameEdge]
          exact containsJ i hi
      have properUnion : I ∪ J ≠ Finset.univ := by
        intro h
        rw [h, Finset.card_univ, Fintype.card_fin] at unionCard
        omega
      obtain ⟨i, hi, j, hj, hij⟩ :=
        cut (I ∪ J) (nonemptyI.mono Finset.subset_union_left) properUnion
      -- The two-vertex overlap with the outside centre meets the common edge.
      have adjInter : (centre i ∩ centre j).card = 2 := by
        have h := Finset.card_union_add_card_inter (centre i) (centre j)
        rw [adjacentCard i j hij, cardCentre i, cardCentre j] at h
        omega
      obtain ⟨v, hv⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
        (containsUnion i hi) Finset.inter_subset_left (by rw [cardCentre i, cardE, adjInter]; decide)
      have hve : v ∈ e := (Finset.mem_inter.mp hv).1
      have hvj : v ∈ centre j := (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2
      have five : (insert j (I ∪ J)).card = 5 := by
        rw [Finset.card_insert_of_notMem hj, unionCard]
      refine ⟨v, ?_⟩
      rw [← five]
      apply Finset.card_le_card
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hvj
      · exact containsUnion k hk hve

end D5.S3.Topology.StableCategory.SharedEdgeTripleCut
