/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; premises=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_cumulative,D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage.entry_covered,D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct.entry_unique
   digest: The weighted connected catalogue determines the ordinary isomorphism-class count for every admissible order at edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueCoverage
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueDistinct
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.DeficitEightSupport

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
    have hi : weights.get i = entryWeight (entries.get i) := by
      have h := congrArg (fun l : List (ℕ × ℕ) ↦ l[i.val]?) weights_eq_entries
      change weights[i.val] = entryWeight entries[i.val]
      simpa [List.getElem?_eq_getElem (show i.val < entries.length from i.isLt),
        List.getElem?_eq_getElem i.isLt] using h.symm
    exact hi.trans (entryWeight_eq i)

theorem originalCount_deficitEight_via_components (n : ℕ) (hd : 8 ≤ n.choose 2) :
    originalCount n (n.choose 2 - 8) = deficitEightCount n := by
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

theorem originalCount_deficitEight_plateau (n : ℕ) (hn : 16 ≤ n) :
    originalCount n (n.choose 2 - 8) = 79 := by
  have hd : 8 ≤ n.choose 2 :=
    (show 8 ≤ (16 : ℕ).choose 2 by decide).trans (Nat.choose_le_choose 2 hn)
  rw [originalCount_deficitEight_via_components n hd]
  simp only [deficitEightCount, min_eq_right hn]
  rfl

theorem originalCount_deficitEight_eq_79_iff (n : ℕ) (hd : 8 ≤ n.choose 2) :
    originalCount n (n.choose 2 - 8) = 79 ↔ 16 ≤ n := by
  refine ⟨?_, originalCount_deficitEight_plateau n⟩
  intro h
  by_contra! hl
  have hs := deficitEight_lt_plateau n hd hl
  rw [h, originalCount_deficitEight_plateau 16 (by decide)] at hs
  exact (Nat.lt_irrefl _) hs

theorem deficitEight_support_histogram (v : Fin 17) :
    Nat.card {a : SupportClasses 16 8 // supportOrder a = v.val} = supportHistogram v.val := by
  rw [supportCountAtOrder_eq_coefficient (show v.val ≤ 16 by omega) eightCatalogue]
  exact eight_coefficient v


end AndresRezan.ConnectedCensus
