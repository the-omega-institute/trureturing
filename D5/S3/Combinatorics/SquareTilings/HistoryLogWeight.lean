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

theorem historyWeight_pos (schedule : ℕ → StageParameters) (vertices : Fin n → Finset V)
    (hp : ∀ i, 0 < (schedule i).p) (hp₁ : ∀ i, (schedule i).p < 1)
    (alive : Finset V) (history : List (Finset (Fin n))) :
    0 < historyWeight (fun i => stageWeight (schedule (i + 1)) vertices)
      (updateAlive vertices) alive history := by
  induction history generalizing alive with
  | nil => simp [historyWeight]
  | cons choice tail ih =>
    exact mul_pos (stageWeight_pos _ _ _ _ (hp _) (hp₁ _)) (ih _)

theorem historyWeight_negLog_lower (schedule : ℕ → StageParameters) (vertices : Fin n → Finset V)
    (hp : ∀ i, 0 < (schedule i).p) (hp₁ : ∀ i, (schedule i).p < 1)
    (alive : Finset V) (stages : ℕ) (history : List (Finset (Fin n)))
    (hHistory : history ∈ admissibleHistories (fun i => availableStep (schedule (i + 1)) vertices)
      (updateAlive vertices) stages alive) :
    historyLogLower schedule vertices alive history ≤
      -Real.log (historyWeight (fun i => stageWeight (schedule (i + 1)) vertices)
        (updateAlive vertices) alive history) := by
  induction stages generalizing alive history with
  | zero =>
    have hEmpty : history = [] := by simpa [admissibleHistories] using hHistory
    simp [hEmpty, historyLogLower, historyWeight]
  | succ stages ih =>
    simp only [admissibleHistories, Finset.mem_biUnion, Finset.mem_map] at hHistory
    obtain ⟨choice, hChoice, tail, ht, rfl⟩ := hHistory
    change historyLogLower schedule vertices alive (choice :: tail) ≤
      -Real.log (historyWeight (fun i => stageWeight (schedule (i + 1)) vertices)
        (updateAlive vertices) alive (choice :: tail))
    have hLength := admissibleHistories_length (fun i => availableStep (schedule (i + 1)) vertices)
      (updateAlive vertices) stages _ ht
    simp only [historyLogLower, historyWeight, hLength]
    rw [Real.log_mul (stageWeight_pos _ _ _ _ (hp _) (hp₁ _)).ne'
      (historyWeight_pos schedule vertices hp hp₁ _ tail).ne', neg_add]
    exact add_le_add (stageWeight_negLog_lower _ _ _ _ hChoice (hp _) (hp₁ _)) (ih _ _ ht)

theorem historyWeight_le_exp (schedule : ℕ → StageParameters) (vertices : Fin n → Finset V)
    (hp : ∀ i, 0 < (schedule i).p) (hp₁ : ∀ i, (schedule i).p < 1)
    (alive : Finset V) (stages : ℕ) (history : List (Finset (Fin n)))
    (hHistory : history ∈ admissibleHistories (fun i => availableStep (schedule (i + 1)) vertices)
      (updateAlive vertices) stages alive) {total : ℝ}
    (hTotal : total ≤ historyLogLower schedule vertices alive history) :
    historyWeight (fun i => stageWeight (schedule (i + 1)) vertices) (updateAlive vertices)
      alive history ≤ Real.exp (-total) := by
  have hLog := hTotal.trans (historyWeight_negLog_lower schedule vertices hp hp₁ alive stages history hHistory)
  have hPos := historyWeight_pos schedule vertices hp hp₁ alive history
  simpa only [Real.exp_log hPos] using Real.exp_le_exp.mpr (le_neg.mp hLog)

end GKWSquareStage

end GKW
