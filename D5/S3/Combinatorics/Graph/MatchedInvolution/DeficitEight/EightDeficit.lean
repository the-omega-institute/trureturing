/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; premises=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.coefficientFast_eq,D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage.entry_covered,D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct.entry_unique
   digest: The weighted connected catalogue determines the ordinary isomorphism-class count for every admissible order at edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueCoverage
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueDistinct

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

noncomputable def entryType (i : Fin entries.length) : UsableTypes 8 := by
  let a := entries.get i
  obtain ⟨hc, hs, he, hw⟩ := (usableFast_iff 8 a.2).mp (entry_valid i)
  have hd := (edgeCount_eq a.2) ▸ he
  let t := ConnectedTypes.ofGraph (graphOf a.2) hc (Set.eq_univ_of_forall hs) hd
  let iso := ConnectedTypes.isoRepresentative hc (Set.eq_univ_of_forall hs) hd
  have hte : t.edges = edgeCount a.2 := by
    exact ((ConnectedTypes.edges_out t).symm.trans (Nat.card_congr iso.mapEdgeSet).symm).trans
      (edgeCount_eq a.2).symm
  have hwit : t.localWitness ↔ HasEdgeFree (graphOf a.2) :=
    (ConnectedTypes.localWitness_out t).symm.trans
      ⟨hasEdgeFree_of_iso iso.symm, hasEdgeFree_of_iso iso⟩
  refine ⟨t, ?_⟩
  classical
  unfold copyStep
  rw [hte, hwit]
  split
  · simpa using he
  · exact hw.resolve_right ‹_›

theorem entryType_injective : Function.Injective entryType := by
  intro i j h
  by_contra hn
  exact entry_unique i j hn (by
    have he := congrArg Subtype.val h
    change ConnectedTypes.ofGraph _ _ _ _ = ConnectedTypes.ofGraph _ _ _ _ at he
    exact (ConnectedTypes.ofGraph_eq_iff _ _ _ _ _ _).mp he)

theorem entryWeight_eq (i : Fin entries.length) : entryWeight (entries.get i) =
    (copyStep (entryType i).val * (entryType i).val.edges,
      copyStep (entryType i).val * (entryType i).val.vertices) := by
  classical
  let a := entries.get i
  let t := (entryType i).val
  obtain ⟨hc, hs, he, _⟩ := (usableFast_iff 8 a.2).mp (entry_valid i)
  let hd : Nat.card (graphOf a.2).edgeSet ≤ 8 := (edgeCount_eq a.2) ▸ he
  let iso : graphOf a.2 ≃g t.representative :=
    ConnectedTypes.isoRepresentative hc (Set.eq_univ_of_forall hs) hd
  have he : t.edges = edgeCount a.2 :=
    ((ConnectedTypes.edges_out t).symm.trans (Nat.card_congr iso.mapEdgeSet).symm).trans (edgeCount_eq _).symm
  have hv : t.vertices = a.1 := by
    simpa only [Fintype.card_fin, ConnectedTypes.vertices_out] using
      (Fintype.card_congr iso.toEquiv).symm
  have hloc : localFast a.2 = true ↔ t.localWitness := (localFast_iff a.2).trans
    ⟨fun h ↦ (ConnectedTypes.localWitness_out t).mp (hasEdgeFree_of_iso iso h),
      fun h ↦ hasEdgeFree_of_iso iso.symm ((ConnectedTypes.localWitness_out t).mpr h)⟩
  change entryWeight a = (copyStep t * t.edges, copyStep t * t.vertices)
  unfold entryWeight copyStep
  rw [he, hv, ← hloc]
  by_cases h : localFast a.2 = true <;> simp [h]


private theorem entryType_surjective : Function.Surjective entryType := by
  intro a
  let t := a.val
  let G := t.representative
  have he := ConnectedTypes.edges_out t
  have ep := ConnectedTypes.edges_pos t
  have hd := ConnectedTypes.edges_le t
  have hc := t.out.property.1
  have hs := t.out.property.2.1
  have hu : 2 * t.edges ≤ 8 ∨ HasEdgeFree G := by
    classical
    have hh := a.property
    change copyStep t * t.edges ≤ 8 at hh
    unfold copyStep at hh
    split at hh
    · exact Or.inr ((ConnectedTypes.localWitness_out t).mpr ‹_›)
    · exact Or.inl hh
  obtain ⟨b, hb, ⟨i⟩⟩ := entry_covered G hc hs he ep hd hu
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  refine ⟨j, Subtype.ext ?_⟩
  change (entryType j).val = t
  unfold entryType
  dsimp only
  apply ConnectedTypes.ofGraph_eq_of_iso_representative _ _ _ t
  rw [hj]
  exact i.symm

noncomputable def eightCatalogue : WeightedCatalogue 8 weights where
  index := Equiv.ofBijective entryType ⟨entryType_injective, entryType_surjective⟩
  weight_eq i := by
    have weights_eq0 : rows0.map entryWeight = weights0 := by
      have localFlag0 : localFast ([(0, 1)] : Labels 2) = false := by
        decide +kernel
      have weightFlag0 : entryWeight ⟨2, [(0, 1)]⟩ = (2, 4) := by
        unfold entryWeight
        dsimp only
        rw [localFlag0]
        decide +kernel
      have localFlag1 : localFast ([(0, 2), (1, 2)] : Labels 3) = true := by
        exact localFast_of_witness ([(0, 2), (1, 2)] : Labels 3) [1, 0, 2] (by decide +kernel)
      have weightFlag1 : entryWeight ⟨3, [(0, 2), (1, 2)]⟩ = (2, 3) := by
        unfold entryWeight
        dsimp only
        rw [localFlag1]
        decide +kernel
      have localFlag2 : localFast ([(0, 1), (0, 2), (1, 2)] : Labels 3) = false := by
        decide +kernel
      have weightFlag2 : entryWeight ⟨3, [(0, 1), (0, 2), (1, 2)]⟩ = (6, 6) := by
        unfold entryWeight
        dsimp only
        rw [localFlag2]
        decide +kernel
      have localFlag3 : localFast ([(0, 3), (1, 2), (2, 3)] : Labels 4) = false := by
        decide +kernel
      have weightFlag3 : entryWeight ⟨4, [(0, 3), (1, 2), (2, 3)]⟩ = (6, 8) := by
        unfold entryWeight
        dsimp only
        rw [localFlag3]
        decide +kernel
      have localFlag4 : localFast ([(0, 3), (1, 3), (2, 3)] : Labels 4) = false := by
        decide +kernel
      have weightFlag4 : entryWeight ⟨4, [(0, 3), (1, 3), (2, 3)]⟩ = (6, 8) := by
        unfold entryWeight
        dsimp only
        rw [localFlag4]
        decide +kernel
      have localFlag5 : localFast ([(0, 2), (0, 3), (1, 2), (1, 3)] : Labels 4) = true := by
        exact localFast_of_witness ([(0, 2), (0, 3), (1, 2), (1, 3)] : Labels 4) [0, 1, 3, 2] (by decide +kernel)
      have weightFlag5 : entryWeight ⟨4, [(0, 2), (0, 3), (1, 2), (1, 3)]⟩ = (4, 4) := by
        unfold entryWeight
        dsimp only
        rw [localFlag5]
        decide +kernel
      simp only [rows0, weights0, List.map_cons, List.map_nil, weightFlag0, weightFlag1, weightFlag2, weightFlag3, weightFlag4, weightFlag5]
    have weights_eq6 : rows6.map entryWeight = weights6 := by
      have localFlag6 : localFast ([(0, 3), (1, 2), (1, 3), (2, 3)] : Labels 4) = false := by
        decide +kernel
      have weightFlag6 : entryWeight ⟨4, [(0, 3), (1, 2), (1, 3), (2, 3)]⟩ = (8, 8) := by
        unfold entryWeight
        dsimp only
        rw [localFlag6]
        decide +kernel
      have localFlag7 : localFast ([(0, 3), (1, 2), (2, 4), (3, 4)] : Labels 5) = true := by
        exact localFast_of_witness ([(0, 3), (1, 2), (2, 4), (3, 4)] : Labels 5) [1, 0, 3, 2, 4] (by decide +kernel)
      have weightFlag7 : entryWeight ⟨5, [(0, 3), (1, 2), (2, 4), (3, 4)]⟩ = (4, 5) := by
        unfold entryWeight
        dsimp only
        rw [localFlag7]
        decide +kernel
      have localFlag8 : localFast ([(0, 3), (1, 4), (2, 4), (3, 4)] : Labels 5) = false := by
        decide +kernel
      have weightFlag8 : entryWeight ⟨5, [(0, 3), (1, 4), (2, 4), (3, 4)]⟩ = (8, 10) := by
        unfold entryWeight
        dsimp only
        rw [localFlag8]
        decide +kernel
      have localFlag9 : localFast ([(0, 4), (1, 4), (2, 4), (3, 4)] : Labels 5) = true := by
        exact localFast_of_witness ([(0, 4), (1, 4), (2, 4), (3, 4)] : Labels 5) [1, 0, 3, 2, 4] (by decide +kernel)
      have weightFlag9 : entryWeight ⟨5, [(0, 4), (1, 4), (2, 4), (3, 4)]⟩ = (4, 5) := by
        unfold entryWeight
        dsimp only
        rw [localFlag9]
        decide +kernel
      have localFlag10 : localFast ([(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)] : Labels 5) = true := by
        exact localFast_of_witness ([(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)] : Labels 5) [0, 1, 2, 4, 3] (by decide +kernel)
      have weightFlag10 : entryWeight ⟨5, [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)]⟩ = (6, 5) := by
        unfold entryWeight
        dsimp only
        rw [localFlag10]
        decide +kernel
      have localFlag11 : localFast ([(0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)] : Labels 5) = true := by
        exact localFast_of_witness ([(0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)] : Labels 5) [1, 0, 3, 2, 4] (by decide +kernel)
      have weightFlag11 : entryWeight ⟨5, [(0, 3), (0, 4), (1, 2), (1, 4), (2, 4), (3, 4)]⟩ = (6, 5) := by
        unfold entryWeight
        dsimp only
        rw [localFlag11]
        decide +kernel
      simp only [rows6, weights6, List.map_cons, List.map_nil, weightFlag6, weightFlag7, weightFlag8, weightFlag9, weightFlag10, weightFlag11]
    have weights_eq12 : rows12.map entryWeight = weights12 := by
      have localFlag12 : localFast ([(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)] : Labels 5) = true := by
        exact localFast_of_witness ([(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)] : Labels 5) [1, 0, 3, 2, 4] (by decide +kernel)
      have weightFlag12 : entryWeight ⟨5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (3, 4)]⟩ = (8, 5) := by
        unfold entryWeight
        dsimp only
        rw [localFlag12]
        decide +kernel
      have localFlag13 : localFast ([(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)] : Labels 6) = true := by
        exact localFast_of_witness ([(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)] : Labels 6) [0, 2, 1, 3, 5, 4] (by decide +kernel)
      have weightFlag13 : entryWeight ⟨6, [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)]⟩ = (6, 6) := by
        unfold entryWeight
        dsimp only
        rw [localFlag13]
        decide +kernel
      have localFlag14 : localFast ([(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] : Labels 6) = true := by
        exact localFast_of_witness ([(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)] : Labels 6) [1, 0, 2, 4, 3, 5] (by decide +kernel)
      have weightFlag14 : entryWeight ⟨6, [(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]⟩ = (6, 6) := by
        unfold entryWeight
        dsimp only
        rw [localFlag14]
        decide +kernel
      have localFlag15 : localFast ([(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) = true := by
        exact localFast_of_witness ([(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) [1, 0, 2, 3, 5, 4] (by decide +kernel)
      have weightFlag15 : entryWeight ⟨6, [(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]⟩ = (6, 6) := by
        unfold entryWeight
        dsimp only
        rw [localFlag15]
        decide +kernel
      have localFlag16 : localFast ([(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)] : Labels 6) = true := by
        exact localFast_of_witness ([(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)] : Labels 6) [0, 2, 1, 4, 3, 5] (by decide +kernel)
      have weightFlag16 : entryWeight ⟨6, [(0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)]⟩ = (8, 6) := by
        unfold entryWeight
        dsimp only
        rw [localFlag16]
        decide +kernel
      have localFlag17 : localFast ([(0, 3), (0, 5), (1, 2), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) = true := by
        exact localFast_of_witness ([(0, 3), (0, 5), (1, 2), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) [1, 0, 3, 2, 5, 4] (by decide +kernel)
      have weightFlag17 : entryWeight ⟨6, [(0, 3), (0, 5), (1, 2), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)]⟩ = (8, 6) := by
        unfold entryWeight
        dsimp only
        rw [localFlag17]
        decide +kernel
      simp only [rows12, weights12, List.map_cons, List.map_nil, weightFlag12, weightFlag13, weightFlag14, weightFlag15, weightFlag16, weightFlag17]
    have weights_eq18 : rows18.map entryWeight = weights18 := by
      have localFlag18 : localFast ([(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) = true := by
        exact localFast_of_witness ([(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) [0, 1, 3, 2, 5, 4] (by decide +kernel)
      have weightFlag18 : entryWeight ⟨6, [(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)]⟩ = (8, 6) := by
        unfold entryWeight
        dsimp only
        rw [localFlag18]
        decide +kernel
      have localFlag19 : localFast ([(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) = true := by
        exact localFast_of_witness ([(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] : Labels 6) [0, 1, 2, 3, 5, 4] (by decide +kernel)
      have weightFlag19 : entryWeight ⟨6, [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]⟩ = (8, 6) := by
        unfold entryWeight
        dsimp only
        rw [localFlag19]
        decide +kernel
      have localFlag20 : localFast ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)
      have weightFlag20 : entryWeight ⟨7, [(0, 3), (1, 2), (2, 5), (3, 4), (4, 6), (5, 6)]⟩ = (6, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag20]
        decide +kernel
      have localFlag21 : localFast ([(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)
      have weightFlag21 : entryWeight ⟨7, [(0, 5), (1, 4), (2, 6), (3, 6), (4, 6), (5, 6)]⟩ = (6, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag21]
        decide +kernel
      have localFlag22 : localFast ([(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) [2, 3, 0, 1, 4, 6, 5] (by decide +kernel)
      have weightFlag22 : entryWeight ⟨7, [(0, 6), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]⟩ = (6, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag22]
        decide +kernel
      have localFlag23 : localFast ([(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)
      have weightFlag23 : entryWeight ⟨7, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]⟩ = (6, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag23]
        decide +kernel
      simp only [rows18, weights18, List.map_cons, List.map_nil, weightFlag18, weightFlag19, weightFlag20, weightFlag21, weightFlag22, weightFlag23]
    have weights_eq24 : rows24.map entryWeight = weights24 := by
      have localFlag24 : localFast ([(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) [2, 3, 0, 1, 4, 6, 5] (by decide +kernel)
      have weightFlag24 : entryWeight ⟨7, [(0, 1), (0, 6), (1, 6), (2, 3), (2, 5), (3, 5), (4, 5), (4, 6)]⟩ = (8, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag24]
        decide +kernel
      have localFlag25 : localFast ([(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)] : Labels 7) [2, 3, 0, 1, 4, 6, 5] (by decide +kernel)
      have weightFlag25 : entryWeight ⟨7, [(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 5), (4, 5), (4, 6)]⟩ = (8, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag25]
        decide +kernel
      have localFlag26 : localFast ([(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) [0, 2, 1, 3, 4, 6, 5] (by decide +kernel)
      have weightFlag26 : entryWeight ⟨7, [(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]⟩ = (8, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag26]
        decide +kernel
      have localFlag27 : localFast ([(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)] : Labels 7) [0, 1, 3, 2, 5, 4, 6] (by decide +kernel)
      have weightFlag27 : entryWeight ⟨7, [(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (3, 6), (4, 6), (5, 6)]⟩ = (8, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag27]
        decide +kernel
      have localFlag28 : localFast ([(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) [1, 0, 2, 4, 3, 6, 5] (by decide +kernel)
      have weightFlag28 : entryWeight ⟨7, [(0, 4), (1, 3), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩ = (8, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag28]
        decide +kernel
      have localFlag29 : localFast ([(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
        exact localFast_of_witness ([(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)
      have weightFlag29 : entryWeight ⟨7, [(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]⟩ = (8, 7) := by
        unfold entryWeight
        dsimp only
        rw [localFlag29]
        decide +kernel
      simp only [rows24, weights24, List.map_cons, List.map_nil, weightFlag24, weightFlag25, weightFlag26, weightFlag27, weightFlag28, weightFlag29]
    have weights_eq30 : rows30.map entryWeight = weights30 := by
      have localFlag30 : localFast ([(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] : Labels 7) = true := by
        exact localFast_of_compact_witness ([(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] : Labels 7) [1, 0, 2, 3, 5, 4, 6] (by decide +kernel)
      have weightFlag30 : entryWeight ⟨7, [(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)]⟩ = (8, 7) := by
        exact entryWeight_of_local_true ([(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] : Labels 7) localFlag30 (edgeCount_of_oriented [(0, 6), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] (by decide +kernel) (by decide +kernel))
      have localFlag31 : localFast ([(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) = true := by
        exact localFast_of_compact_witness ([(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) [1, 0, 3, 2, 5, 4, 6] (by decide +kernel)
      have weightFlag31 : entryWeight ⟨7, [(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)]⟩ = (8, 7) := by
        exact entryWeight_of_local_true ([(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] : Labels 7) localFlag31 (edgeCount_of_oriented [(0, 6), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] (by decide +kernel) (by decide +kernel))
      have localFlag32 : localFast ([(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) = true := by
        exact localFast_of_compact_witness ([(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) [1, 0, 2, 3, 4, 6, 5] (by decide +kernel)
      have weightFlag32 : entryWeight ⟨7, [(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]⟩ = (8, 7) := by
        exact entryWeight_of_local_true ([(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] : Labels 7) localFlag32 (edgeCount_of_oriented [(0, 6), (1, 5), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)] (by decide +kernel) (by decide +kernel))
      have localFlag33 : localFast ([(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] : Labels 8) [0, 2, 1, 3, 5, 4, 7, 6] (by decide +kernel)
      have weightFlag33 : entryWeight ⟨8, [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] : Labels 8) localFlag33 (edgeCount_of_oriented [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)] (by decide +kernel) (by decide +kernel))
      have localFlag34 : localFast ([(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] : Labels 8) [1, 0, 4, 5, 2, 3, 7, 6] (by decide +kernel)
      have weightFlag34 : entryWeight ⟨8, [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] : Labels 8) localFlag34 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)] (by decide +kernel) (by decide +kernel))
      have localFlag35 : localFast ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) [1, 0, 3, 2, 4, 5, 7, 6] (by decide +kernel)
      have weightFlag35 : entryWeight ⟨8, [(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) localFlag35 (edgeCount_of_oriented [(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel))
      simp only [rows30, weights30, List.map_cons, List.map_nil, weightFlag30, weightFlag31, weightFlag32, weightFlag33, weightFlag34, weightFlag35]
    have weights_eq36 : rows36.map entryWeight = weights36 := by
      have localFlag36 : localFast ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) [1, 0, 3, 2, 5, 4, 7, 6] (by decide +kernel)
      have weightFlag36 : entryWeight ⟨8, [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) localFlag36 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel))
      have localFlag37 : localFast ([(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel)
      have weightFlag37 : entryWeight ⟨8, [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) localFlag37 (edgeCount_of_oriented [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel))
      have localFlag38 : localFast ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] : Labels 8) [1, 0, 2, 4, 3, 5, 7, 6] (by decide +kernel)
      have weightFlag38 : entryWeight ⟨8, [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] : Labels 8) localFlag38 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel))
      have localFlag39 : localFast ([(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) [1, 0, 2, 4, 3, 6, 5, 7] (by decide +kernel)
      have weightFlag39 : entryWeight ⟨8, [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] : Labels 8) localFlag39 (edgeCount_of_oriented [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel))
      have localFlag40 : localFast ([(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel)
      have weightFlag40 : entryWeight ⟨8, [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) localFlag40 (edgeCount_of_oriented [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel))
      have localFlag41 : localFast ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) [1, 0, 3, 2, 5, 4, 6, 7] (by decide +kernel)
      have weightFlag41 : entryWeight ⟨8, [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] : Labels 8) localFlag41 (edgeCount_of_oriented [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)] (by decide +kernel) (by decide +kernel))
      simp only [rows36, weights36, List.map_cons, List.map_nil, weightFlag36, weightFlag37, weightFlag38, weightFlag39, weightFlag40, weightFlag41]
    have weights_eq42 : rows42.map entryWeight = weights42 := by
      have localFlag42 : localFast ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) [1, 0, 3, 2, 4, 6, 5, 7] (by decide +kernel)
      have weightFlag42 : entryWeight ⟨8, [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]⟩ = (8, 8) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : Labels 8) localFlag42 (edgeCount_of_oriented [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] (by decide +kernel) (by decide +kernel))
      have localFlag43 : localFast ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)
      have weightFlag43 : entryWeight ⟨9, [(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) localFlag43 (edgeCount_of_oriented [(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))
      have localFlag44 : localFast ([(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 6, 8, 7] (by decide +kernel)
      have weightFlag44 : entryWeight ⟨9, [(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)] : Labels 9) localFlag44 (edgeCount_of_oriented [(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)] (by decide +kernel) (by decide +kernel))
      have localFlag45 : localFast ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)
      have weightFlag45 : entryWeight ⟨9, [(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) localFlag45 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))
      have localFlag46 : localFast ([(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)
      have weightFlag46 : entryWeight ⟨9, [(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)] : Labels 9) localFlag46 (edgeCount_of_oriented [(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))
      have localFlag47 : localFast ([(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)] : Labels 9) [2, 3, 0, 1, 4, 6, 5, 8, 7] (by decide +kernel)
      have weightFlag47 : entryWeight ⟨9, [(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)] : Labels 9) localFlag47 (edgeCount_of_oriented [(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)] (by decide +kernel) (by decide +kernel))
      simp only [rows42, weights42, List.map_cons, List.map_nil, weightFlag42, weightFlag43, weightFlag44, weightFlag45, weightFlag46, weightFlag47]
    have weights_eq48 : rows48.map entryWeight = weights48 := by
      have localFlag48 : localFast ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) [2, 3, 0, 1, 5, 4, 7, 6, 8] (by decide +kernel)
      have weightFlag48 : entryWeight ⟨9, [(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) localFlag48 (edgeCount_of_oriented [(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))
      have localFlag49 : localFast ([(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)
      have weightFlag49 : entryWeight ⟨9, [(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) localFlag49 (edgeCount_of_oriented [(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))
      have localFlag50 : localFast ([(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)] : Labels 9) [3, 4, 5, 0, 1, 2, 6, 8, 7] (by decide +kernel)
      have weightFlag50 : entryWeight ⟨9, [(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)] : Labels 9) localFlag50 (edgeCount_of_oriented [(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)] (by decide +kernel) (by decide +kernel))
      have localFlag51 : localFast ([(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) = true := by
        exact localFast_of_compact_witness ([(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) [1, 0, 3, 2, 5, 4, 7, 6, 8] (by decide +kernel)
      have weightFlag51 : entryWeight ⟨9, [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]⟩ = (8, 9) := by
        exact entryWeight_of_local_true ([(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] : Labels 9) localFlag51 (edgeCount_of_oriented [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)] (by decide +kernel) (by decide +kernel))
      simp only [rows48, weights48, List.map_cons, List.map_nil, weightFlag48, weightFlag49, weightFlag50, weightFlag51]
    have weights_eq_entries : entries.map entryWeight = weights := by
      simp only [entries, List.map_append, weights_eq0, weights_eq6, weights_eq12, weights_eq18, weights_eq24, weights_eq30, weights_eq36, weights_eq42, weights_eq48]
      rfl
    have hi : weights.get i = entryWeight (entries.get i) := by
      have h := congrArg (fun l : List (ℕ × ℕ) ↦ l[i.val]?) weights_eq_entries
      change weights[i.val] = entryWeight entries[i.val]
      simpa [List.getElem?_eq_getElem (show i.val < entries.length from i.isLt),
        List.getElem?_eq_getElem i.isLt] using h.symm
    exact hi.trans (entryWeight_eq i)

theorem originalCount_deficitEight_via_components (n : ℕ) (hd : 8 ≤ n.choose 2) :
    originalCount n (n.choose 2 - 8) = deficitEightCount n := by
  have weights_positive : ∀ w ∈ weights, 0 < w.1 := by
    intro w hw
    have h : weights.all (fun a => decide (0 < a.1)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h w hw)

  have eight_coefficient : ∀ v : Fin 17,
      WeightedConvolution.coefficient weights 8 v.val = supportHistogram v.val := by
    intro v
    rw [← coefficientFast_eq weights weights_positive]
    have checked : ∀ k : Fin 17, coefficientFast weights 8 k.val = supportHistogram k.val := by
      decide +kernel
    exact checked v

  have eight_cumulative (n : Fin 17) :
      WeightedConvolution.cumulative weights 8 n.val = deficitEightCount n.val := by
    unfold WeightedConvolution.cumulative
    calc
      _ = ∑ v ∈ Finset.range (n.val + 1), supportHistogram v := by
        apply Finset.sum_congr rfl
        intro v hv
        exact eight_coefficient ⟨v, by have := Finset.mem_range.mp hv; omega⟩
      _ = _ := by
        have checked : ∀ k : Fin 17,
            (∑ v ∈ Finset.range (k.val + 1), supportHistogram v) = deficitEightCount k.val := by
          decide +kernel
        exact checked n
  rw [originalCount_eq_cumulative hd eightCatalogue]
  let k : Fin 17 := ⟨min n 16, by omega⟩
  have hk := eight_cumulative k
  change WeightedConvolution.cumulative weights 8 (min n 16) = deficitEightCount (min n 16) at hk
  simpa only [deficitEightCount, min_assoc, min_self] using hk

/-- Exact ordinary isomorphism-class counts for arXiv:2611.06703v1, Section 1
and Problem 8.1. The bound supplies the natural-number subtraction in the edge parameter. -/
theorem paper_deficit_eight (n : ℕ) (hd : 8 ≤ n.choose 2) :
    Nat.card (Quotient (originalIsoSetoid n (n.choose 2 - 8))) =
      [1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78, 79][min n 16 - 5]?.getD 0 := by
  change originalCount n (n.choose 2 - 8) = _
  rw [originalCount_deficitEight_via_components n hd]
  have h5 : 5 ≤ n := by
    by_contra! h
    have h4 : n ≤ 4 := by omega
    have hc := Nat.choose_le_choose 2 h4
    have h6 : (4 : ℕ).choose 2 = 6 := by decide
    omega
  have hmin : 5 ≤ min n 16 := Nat.le_min.mpr ⟨h5, by decide⟩
  have hmax : min n 16 ≤ 16 := min_le_right n 16
  unfold deficitEightCount
  generalize min n 16 = k at hmin hmax ⊢
  interval_cases k <;> rfl

end AndresRezan.ConnectedCensus
