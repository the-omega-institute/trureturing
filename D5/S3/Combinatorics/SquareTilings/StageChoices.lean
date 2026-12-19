/- GID: D5/S3/Combinatorics/SquareTilings/StageChoices
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage choices for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageRestriction
import D5.S3.Combinatorics.SquareTilings.BernoulliWeights
import D5.S3.Combinatorics.SquareTilings.StageHistories

/-! Develop stage choices for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

noncomputable def globalEdgeEmbedding (kept : Finset (Fin n)) : Fin kept.card ↪ Fin n :=
  ⟨fun i => (edgeIndex kept i).val,
    fun _ _ h => (edgeIndex kept).injective (Subtype.ext h)⟩

noncomputable def globalMarkSet (kept : Finset (Fin n)) (marks : Fin kept.card → Bool) :
    Finset (Fin n) :=
  (markedEdges marks).map (globalEdgeEmbedding kept)

theorem globalMarkSet_injective (kept : Finset (Fin n)) : Function.Injective (globalMarkSet kept) := by
  intro x y h
  unfold globalMarkSet at h
  have he := Finset.map_injective (f := globalEdgeEmbedding kept) h
  funext i
  have hm : i ∈ markedEdges x ↔ i ∈ markedEdges y := he ▸ Iff.rfl
  simp only [markedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  cases hx : x i <;> cases hy : y i <;> simp_all

noncomputable def availableMarkSets (kept : Finset (Fin n))
    (good : (Fin kept.card → Bool) → Prop) [DecidablePred good] :
    Finset (Finset (Fin n)) :=
  (Finset.univ.filter good).map ⟨globalMarkSet kept, globalMarkSet_injective kept⟩

noncomputable def recoverMarks (kept choice : Finset (Fin n)) : Fin kept.card → Bool :=
  fun i => decide ((edgeIndex kept i).val ∈ choice)

theorem recoverMarks_globalMarkSet (kept : Finset (Fin n)) (marks : Fin kept.card → Bool) :
    recoverMarks kept (globalMarkSet kept marks) = marks := by
  funext i
  have hm : (edgeIndex kept i).val ∈ globalMarkSet kept marks ↔ marks i = true := by
    unfold globalMarkSet
    rw [show (edgeIndex kept i).val = globalEdgeEmbedding kept i from rfl]
    rw [Finset.mem_map']
    simp [markedEdges]
  cases hx : marks i <;> simp [recoverMarks, hm, hx]

theorem availableMarkSets_weight_sum (kept : Finset (Fin n)) (p : ℝ)
    (good : (Fin kept.card → Bool) → Prop) [DecidablePred good] :
    (∑ choice ∈ availableMarkSets kept good, gkwBernoulliWeight p (recoverMarks kept choice)) =
      gkwBernoulliProb p good := by
  rw [gkwBernoulliProb_eq_sum, availableMarkSets, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro marks _
  change gkwBernoulliWeight p (recoverMarks kept (globalMarkSet kept marks)) = _
  rw [recoverMarks_globalMarkSet]

noncomputable def updateAlive (vertices : Fin n → Finset V) (alive : Finset V)
    (choice : Finset (Fin n)) : Finset V :=
  alive \ choice.biUnion vertices

theorem updateAlive_globalMarkSet (vertices : Fin n → Finset V) (alive : Finset V)
    (marks : Fin (remainingEdges vertices alive).card → Bool) :
    updateAlive vertices alive (globalMarkSet (remainingEdges vertices alive) marks) =
      alive \ removedVertices (currentEdges vertices alive) marks := by
  unfold updateAlive
  apply congrArg (fun removed : Finset V => alive \ removed)
  ext u
  simp only [globalMarkSet, removedVertices, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hu⟩
    exact ⟨i, hi, hu⟩
  · rintro ⟨i, hi, hu⟩
    exact ⟨globalEdgeEmbedding _ i, ⟨i, hi, rfl⟩, hu⟩

end GKWSquareStage

end GKW
