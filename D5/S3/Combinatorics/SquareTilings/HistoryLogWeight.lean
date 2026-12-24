/- GID: D5/S3/Combinatorics/SquareTilings/HistoryLogWeight
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop history log weight for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.HistoryFibers

/-! Develop history log weight for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

theorem stageWeight_pos (q : StageParameters) (vertices : Fin n → Finset V)
    (alive : Finset V) (choice : Finset (Fin n)) (hp : 0 < q.p) (hp₁ : q.p < 1) :
    0 < stageWeight q vertices alive choice := by
  unfold stageWeight gkwBernoulliWeight
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact hp
  · exact sub_pos.mpr hp₁

theorem choice_card_eq_marks {q : StageParameters} {vertices : Fin n → Finset V}
    {alive : Finset V} {choice : Finset (Fin n)} (hChoice : choice ∈ availableStep q vertices alive) :
    (markedEdges (recoverMarks (remainingEdges vertices alive) choice)).card = choice.card := by
  obtain ⟨marks, _, rfl⟩ := availableStep_iff.mp hChoice
  rw [recoverMarks_globalMarkSet, globalMarkSet, Finset.card_map]

theorem stageWeight_negLog_lower (q : StageParameters) (vertices : Fin n → Finset V)
    (alive : Finset V) (choice : Finset (Fin n)) (hChoice : choice ∈ availableStep q vertices alive)
    (hp : 0 < q.p) (hp₁ : q.p < 1) :
    (choice.card : ℝ) * Real.log q.p⁻¹ +
      ((remainingEdges vertices alive).card - choice.card : ℝ) * q.p ≤
        -Real.log (stageWeight q vertices alive choice) := by
  unfold stageWeight
  rw [← choice_card_eq_marks hChoice]
  exact gkwBernoulliWeight_negLog_lower hp hp₁ _

noncomputable def historyLogLower (schedule : ℕ → StageParameters) (vertices : Fin n → Finset V) :
    Finset V → List (Finset (Fin n)) → ℝ
  | _, [] => 0
  | alive, choice :: tail =>
    let q := schedule (tail.length + 1)
    (choice.card : ℝ) * Real.log q.p⁻¹ +
      ((remainingEdges vertices alive).card - choice.card : ℝ) * q.p +
      historyLogLower schedule vertices (updateAlive vertices alive choice) tail

end GKWSquareStage

end GKW
