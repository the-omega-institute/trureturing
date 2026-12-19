/- GID: D5/S3/Combinatorics/SquareTilings/HistoryMatching
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop history matching for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageSchedule

/-! Develop history matching for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

noncomputable def retainedStep (vertices : Fin n → Finset V) (alive : Finset V)
    (choice : Finset (Fin n)) : Finset (Fin n) :=
  let kept := remainingEdges vertices alive
  (isolatedEdges (currentEdges vertices alive) (recoverMarks kept choice)).map
    (globalEdgeEmbedding kept)

theorem retainedStep_subset_choice (vertices : Fin n → Finset V) (alive : Finset V)
    (choice : Finset (Fin n)) : retainedStep vertices alive choice ⊆ choice := by
  intro edge he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  exact of_decide_eq_true h

theorem retainedStep_pairwise (vertices : Fin n → Finset V) (alive : Finset V)
    (choice : Finset (Fin n)) :
    ((retainedStep vertices alive choice : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint vertices := by
  intro edge he f hf hne
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hf
  exact isolatedEdges_pairwise (currentEdges vertices alive)
    (recoverMarks (remainingEdges vertices alive) choice) hi hj (fun h => hne (congrArg _ h))

theorem retainedStep_vertices_subset (vertices : Fin n → Finset V) (alive : Finset V)
    (choice : Finset (Fin n)) {e : Fin n} (he : e ∈ retainedStep vertices alive choice) :
    vertices e ⊆ alive := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
  exact currentEdges_sub vertices alive i

theorem retainedStep_disjoint_next (vertices : Fin n → Finset V) (alive : Finset V)
    (choice : Finset (Fin n)) {e : Fin n} (he : e ∈ retainedStep vertices alive choice) :
    Disjoint (vertices e) (updateAlive vertices alive choice) := by
  apply Finset.disjoint_left.mpr
  intro v hv hNext
  exact (Finset.mem_sdiff.mp hNext).2
    (Finset.mem_biUnion.mpr ⟨e, retainedStep_subset_choice vertices alive choice he, hv⟩)

noncomputable def retainedHistory (vertices : Fin n → Finset V) :
    Finset V → List (Finset (Fin n)) → Finset (Fin n)
  | _, [] => ∅
  | alive, choice :: history =>
    retainedStep vertices alive choice ∪
      retainedHistory vertices (updateAlive vertices alive choice) history

theorem retainedHistory_vertices_subset (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) :
    ∀ e ∈ retainedHistory vertices alive history, vertices e ⊆ alive := by
  induction history generalizing alive with
  | nil => simp [retainedHistory]
  | cons choice tail ih =>
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact retainedStep_vertices_subset vertices alive choice h
    · exact (ih (updateAlive vertices alive choice) e h).trans Finset.sdiff_subset

theorem retainedHistory_pairwise (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) :
    ((retainedHistory vertices alive history : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint vertices := by
  induction history generalizing alive with
  | nil => simp [retainedHistory]
  | cons choice tail ih =>
    intro e he f hf hne
    let next := updateAlive vertices alive choice
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact retainedStep_pairwise vertices alive choice he hf hne
    · exact (retainedStep_disjoint_next vertices alive choice he).mono_right
        (retainedHistory_vertices_subset vertices next tail f hf)
    · exact ((retainedStep_disjoint_next vertices alive choice hf).mono_right
        (retainedHistory_vertices_subset vertices next tail e he)).symm
    · exact ih next he hf hne

noncomputable def finalAlive (vertices : Fin n → Finset V) :
    Finset V → List (Finset (Fin n)) → Finset V
  | alive, [] => alive
  | alive, choice :: tail => finalAlive vertices (updateAlive vertices alive choice) tail

noncomputable def totalDiscarded (vertices : Fin n → Finset V) :
    Finset V → List (Finset (Fin n)) → ℕ
  | _, [] => 0
  | alive, choice :: tail =>
    (choice \ retainedStep vertices alive choice).card +
      totalDiscarded vertices (updateAlive vertices alive choice) tail

theorem retainedHistory_holes_le (vertices : Fin n → Finset V) (hsize : ∀ e, (vertices e).card = 4)
    (alive : Finset V) (history : List (Finset (Fin n))) :
    (alive \ (retainedHistory vertices alive history).biUnion vertices).card ≤
      (finalAlive vertices alive history).card + 4 * totalDiscarded vertices alive history := by
  classical
  induction history generalizing alive with
  | nil => simp [retainedHistory, finalAlive, totalDiscarded]
  | cons choice tail ih =>
    let next := updateAlive vertices alive choice
    let nextHoles := next \ (retainedHistory vertices next tail).biUnion vertices
    let lost := choice \ retainedStep vertices alive choice
    have hSubset : (alive \ (retainedHistory vertices alive (choice :: tail)).biUnion vertices) ⊆
        nextHoles ∪ lost.biUnion vertices := by
      intro v hv
      obtain ⟨hAlive, hNotCovered⟩ := Finset.mem_sdiff.mp hv
      by_cases hNext : v ∈ next
      · apply Finset.mem_union_left
        apply Finset.mem_sdiff.mpr
        refine ⟨hNext, ?_⟩
        intro h
        obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp h
        exact hNotCovered (Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_right _ he, hve⟩)
      · apply Finset.mem_union_right
        have hHit : v ∈ choice.biUnion vertices := by
          by_contra h
          exact hNext (Finset.mem_sdiff.mpr ⟨hAlive, h⟩)
        obtain ⟨e, he, hvEdge⟩ := Finset.mem_biUnion.mp hHit
        refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, ?_⟩, hvEdge⟩
        intro h
        exact hNotCovered (Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_left _ h, hvEdge⟩)
    have hLost : (lost.biUnion vertices).card ≤ lost.card * 4 :=
      Finset.card_biUnion_le_card_mul lost vertices 4 (fun e _ => (hsize e).le)
    have hTail := ih next
    calc
      _ ≤ (nextHoles ∪ lost.biUnion vertices).card := Finset.card_le_card hSubset
      _ ≤ nextHoles.card + (lost.biUnion vertices).card := Finset.card_union_le _ _
      _ ≤ _ := by
        change nextHoles.card ≤ _ at hTail
        change _ ≤ (finalAlive vertices next tail).card + 4 * (lost.card + totalDiscarded vertices next tail)
        omega

theorem discardedStep_eq_collisionCount {q : StageParameters} {vertices : Fin n → Finset V}
    {alive : Finset V} {choice : Finset (Fin n)} (hChoice : choice ∈ availableStep q vertices alive) :
    ((choice \ retainedStep vertices alive choice).card : ℝ) =
      collisionCount (edgeNeighbors (currentEdges vertices alive))
        (recoverMarks (remainingEdges vertices alive) choice) := by
  obtain ⟨marks, _, rfl⟩ := availableStep_iff.mp hChoice
  rw [recoverMarks_globalMarkSet]
  have hChoiceCard : (globalMarkSet (remainingEdges vertices alive) marks).card =
      (markedEdges marks).card := Finset.card_map _
  have hKeptCard : (retainedStep vertices alive (globalMarkSet (remainingEdges vertices alive) marks)).card =
      (isolatedEdges (currentEdges vertices alive) marks).card := by
    dsimp only [retainedStep]
    rw [recoverMarks_globalMarkSet, Finset.card_map]
  rw [Finset.card_sdiff_of_subset (retainedStep_subset_choice _ _ _)]
  rw [Nat.cast_sub (Finset.card_le_card (retainedStep_subset_choice _ _ _)), hChoiceCard, hKeptCard]
  have hCount := isolatedEdges_eq_count (currentEdges vertices alive) marks
  rw [markedCount_eq_card] at hCount
  linarith only [hCount]

end GKWSquareStage

end GKW
