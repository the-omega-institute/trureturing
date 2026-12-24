/- GID: D5/S3/Combinatorics/SquareTilings/SquarePackings
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square packings for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.SquareHypergraph
import D5.S3.Combinatorics.SquareTilings.HistoryLogWeight

/-! Develop square packings for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

abbrev SquareEdge (d : ℕ) := Fin (Fintype.card {B : Set (GKWPoint 2 d) // gkwCube B 2})

noncomputable def squarePack (d : ℕ) (edges : Finset (SquareEdge d)) :
    Set (Set (GKWPoint 2 d)) :=
  (fun i => (squareIndex d i).val) '' ↑edges

theorem squarePack_injective (d : ℕ) : Function.Injective (squarePack d) := by
  have h : Function.Injective (fun i => (squareIndex d i).val) :=
    fun _ _ hij => (squareIndex d).injective (Subtype.ext hij)
  intro E F heq
  exact Finset.coe_injective (Set.image_injective.mpr h heq)

theorem squarePack_partition (d : ℕ) (edges : Finset (SquareEdge d))
    (hMatch : (↑edges : Set (SquareEdge d)).PairwiseDisjoint (squareVertices d)) :
    squarePack d edges ∈ gkwPartitions 2 d {2}
      (((edges.biUnion (squareVertices d)) : Set (GKWPoint 2 d))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro B ⟨i, _, rfl⟩
    exact ⟨2, rfl, (squareIndex d i).property⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    have hDis := hMatch hi hj (fun h => hne (congrArg (fun i => (squareIndex d i).val) h))
    apply Set.disjoint_left.mpr
    intro v hv hj'
    exact Finset.disjoint_left.mp hDis
      (by simpa [squareVertices] using hv) (by simpa [squareVertices] using hj')
  · ext v
    simp only [squarePack, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and,
      Finset.mem_coe, Finset.mem_biUnion]
    simp [squareVertices]

noncomputable def historyPackings (d : ℕ) (histories : Finset (List (Finset (SquareEdge d)))) :
    Set (Set (Set (GKWPoint 2 d))) :=
  squarePack d '' ↑(histories.image (retainedHistory (squareVertices d) Finset.univ))

theorem historyPackings_card (d : ℕ) (histories : Finset (List (Finset (SquareEdge d)))) :
    (historyPackings d histories).ncard =
      (histories.image (retainedHistory (squareVertices d) Finset.univ)).card := by
  rw [historyPackings, Set.ncard_image_of_injective _ (squarePack_injective d), Set.ncard_coe_finset]

theorem historyPackings_small_holes (d : ℕ) (histories : Finset (List (Finset (SquareEdge d))))
    (holeBound : ℕ)
    (hHoles : ∀ h ∈ histories,
      (finalAlive (squareVertices d) Finset.univ h).card +
        4 * totalDiscarded (squareVertices d) Finset.univ h ≤ holeBound) :
    ∀ P ∈ historyPackings d histories, ∃ U ∈ gkwSmallHoleSets d holeBound,
      P ∈ gkwPartitions 2 d {2} Uᶜ := by
  classical
  rintro P ⟨E, he, rfl⟩
  obtain ⟨history, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
  let covered := (retainedHistory (squareVertices d) Finset.univ history).biUnion (squareVertices d)
  let holes := (↑covered : Set (GKWPoint 2 d))ᶜ
  have hCard : holes.ncard = ((Finset.univ : Finset (GKWPoint 2 d)) \ covered).card := by
    rw [← Set.ncard_coe_finset]
    simp [holes]
  have hSmall : holes.ncard ≤ holeBound := by
    rw [hCard]
    exact (retainedHistory_holes_le (squareVertices d) (squareVertices_size d) _ history).trans
      (hHoles history ht)
  refine ⟨holes, ?_, ?_⟩
  · unfold gkwSmallHoleSets
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSmall⟩
  · rw [show holesᶜ = ↑covered by simp [holes]]
    exact squarePack_partition d _ (retainedHistory_pairwise _ _ _)

end GKWSquareStage

end GKW
