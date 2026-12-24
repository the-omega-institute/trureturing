/- GID: D5/S3/Combinatorics/SquareTilings/LowerStageStatistics
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower stage statistics for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerSquareHistories

/-! Develop lower stage statistics for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

theorem availableStep_mark_count {q : StageParameters} {vertices : Fin n → Finset V}
    {alive : Finset V} {choice : Finset (Fin n)} (hChoice : choice ∈ availableStep q vertices alive) :
    |(choice.card : ℝ) - (remainingEdges vertices alive).card * q.p| ≤ q.markDeviation := by
  obtain ⟨marks, hGood, hGlobal⟩ := availableStep_iff.mp hChoice
  have hCard : (markedEdges marks).card = choice.card := by
    rw [← hGlobal, globalMarkSet, Finset.card_map]
  exact (by simpa only [markedCount_eq_card, hCard] using hGood.2.1.le)

theorem availableStep_discard_count {q : StageParameters} {vertices : Fin n → Finset V}
    {alive : Finset V} {choice : Finset (Fin n)} (hChoice : choice ∈ availableStep q vertices alive) :
    ((choice \ retainedStep vertices alive choice).card : ℝ) ≤
      q.collisionCap (remainingEdges vertices alive).card := by
  rw [discardedStep_eq_collisionCount hChoice]
  obtain ⟨marks, hGood, rfl⟩ := availableStep_iff.mp hChoice
  rw [recoverMarks_globalMarkSet]
  exact hGood.2.2.le

theorem squareStage_expected_marks {d i : ℕ} {alive : Finset (GKWPoint 2 d)}
    (hd : 1 < d) (hc : 0 < (squareStage d i).center)
    (hg : ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center)
    (hBand : DegreeBand (squareVertices d) (squareStage d i) alive) :
    ((remainingEdges (squareVertices d) alive).card : ℝ) * (squareStage d i).p ≤
      (alive.card : ℝ) * (squareMarkRate d * (1 + squareMarkRate d)) / 4 := by
  let q := squareStage d i
  let r := squareMarkRate d
  have hr : 0 ≤ r := (squareMarkRate_pos hd).le
  have hcR : 0 < (q.center : ℝ) := by exact_mod_cast hc
  have hEdge := (abs_le.mp (edgeCount_drift (currentEdges (squareVertices d) alive)
    alive q.center q.gap (fun e => squareVertices_size d _) (currentEdges_sub (squareVertices d) alive)
    (fun v hv => (hBand v hv).1) (fun v hv => (hBand v hv).2))).2
  have hG := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) alive.card)
  have hA : 4 * ((remainingEdges (squareVertices d) alive).card : ℝ) ≤
      (alive.card : ℝ) * (q.center * (1 + r)) := by nlinarith only [hEdge, hG]
  have h := mul_le_mul_of_nonneg_right hA (div_nonneg hr hcR.le)
  have hScale : ((alive.card : ℝ) * (q.center * (1 + r))) * (r / (q.center : ℝ)) =
      (alive.card : ℝ) * (r * (1 + r)) := by
    field_simp
  rw [hScale] at h
  change ((remainingEdges (squareVertices d) alive).card : ℝ) * (r / (q.center : ℝ)) ≤ _
  linarith only [h]

noncomputable def squareEnvelopeEnd (d : ℕ) : ℝ :=
  Real.exp (52 * squareMarkRate d ^ 2 * squareRounds d) - 1

theorem squareEnvelopeEnd_nonneg (d : ℕ) : 0 ≤ squareEnvelopeEnd d := by
  unfold squareEnvelopeEnd
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

theorem squareStage_size_upper {d i : ℕ} {alive : Finset (GKWPoint 2 d)}
    (hBand : squareSizeBand d i alive.card) (hi : i ≤ squareRounds d) :
    (alive.card : ℝ) ≤ (1 + squareEnvelopeEnd d) * squareVertexRef d i := by
  have h := (abs_le.mp hBand).2
  have hR : 0 ≤ squareVertexRef d i := by unfold squareVertexRef; positivity
  have he := mul_le_mul_of_nonneg_left (squareSizeEnvelope_le_atEnd (d := d) hi) hR
  unfold squareEnvelopeEnd
  nlinarith only [h, he]

noncomputable def squareMarkDensityUpper (d : ℕ) : ℝ :=
  (1 + squareEnvelopeEnd d) * (1 + squareMarkRate d) + 2 * squareMarkRate d

theorem squareStage_mark_upper {d i : ℕ} {alive : Finset (GKWPoint 2 d)} {choice : Finset (SquareEdge d)}
    (hd : 1 < d) (hc : 0 < (squareStage d i).center)
    (hg : ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center)
    (hi : i ≤ squareRounds d)
    (hDegree : DegreeBand (squareVertices d) (squareStage d i) alive)
    (hSize : squareSizeBand d i alive.card)
    (hChoice : choice ∈ availableStep (squareStage d i) (squareVertices d) alive) :
    (choice.card : ℝ) ≤ squareMarkDensityUpper d * squareMarkRate d * squareVertexRef d i / 4 := by
  have hMark := (abs_le.mp (availableStep_mark_count hChoice)).2
  have hExpected := squareStage_expected_marks hd hc hg hDegree
  have hSizeUpper := squareStage_size_upper hSize hi
  have hRate : 0 ≤ squareMarkRate d := (squareMarkRate_pos hd).le
  have hSecond := mul_le_mul_of_nonneg_right hSizeUpper
    (show 0 ≤ squareMarkRate d * (1 + squareMarkRate d) / 4 by positivity)
  change (choice.card : ℝ) - _ ≤ squareMarkRate d ^ 2 * squareVertexRef d i / 2 at hMark
  unfold squareMarkDensityUpper
  nlinarith only [hMark, hExpected, hSecond]

theorem squareStage_discard_upper {d i : ℕ} {alive : Finset (GKWPoint 2 d)} {choice : Finset (SquareEdge d)}
    (hd : 1 < d) (hr : squareMarkRate d ≤ 1 / 2) (hc : 0 < (squareStage d i).center)
    (hg : ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center)
    (hDegree : DegreeBand (squareVertices d) (squareStage d i) alive)
    (hChoice : choice ∈ availableStep (squareStage d i) (squareVertices d) alive) :
    ((choice \ retainedStep (squareVertices d) alive choice).card : ℝ) ≤
      4 * squareMarkRate d ^ 2 * (2 : ℝ)^d := by
  let q := squareStage d i
  let r := squareMarkRate d
  let N := (2 : ℝ)^d
  let m := (remainingEdges (squareVertices d) alive).card
  have hr₀ : 0 ≤ r := (squareMarkRate_pos hd).le
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hExpected := squareStage_expected_marks hd hc hg hDegree
  have hTot : (alive.card : ℝ) ≤ N := by
    have hn := Finset.card_le_univ alive
    rw [show Fintype.card (GKWPoint 2 d) = 2^d by simp [GKWPoint]] at hn
    dsimp [N]
    exact_mod_cast hn
  have hExpected' : (m : ℝ) * q.p ≤ N * (r * (1 + r)) / 4 := by
    exact hExpected.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hTot (by positivity)) (by norm_num))
  have hMean := squareStage_p_maxDegree hr hc hg
  have hP := (squareStage_p_bounds hd hr hc).1.le
  have hProduct := mul_le_mul hExpected' hMean
    (mul_nonneg hP (Nat.cast_nonneg (α := ℝ) q.maxDegree))
    (by positivity : 0 ≤ N * (r * (1 + r)) / 4)
  have hProduct' : (m : ℝ) * (4 * q.maxDegree : ℕ) * q.p^2 ≤ 3 * r^2 * N := by
    push_cast
    have hBudget := mul_le_mul_of_nonneg_left (show 2 * (1 + r) ≤ 3 by linarith only [hr])
      (show 0 ≤ r^2 * N by positivity)
    nlinarith only [hProduct, hBudget]
  have hRef : squareVertexRef d i ≤ N := by
    unfold squareVertexRef
    apply mul_le_of_le_one_right hN
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr₀) (by positivity)
  have hDeviation := mul_le_mul_of_nonneg_left hRef (sq_nonneg r)
  apply (availableStep_discard_count hChoice).trans
  change (m : ℝ) * (4 * q.maxDegree : ℕ) * q.p^2 + r^2 * squareVertexRef d i / 2 ≤ _
  nlinarith only [hProduct', hDeviation, mul_nonneg (sq_nonneg r) hN]


end GKWSquareStage

end GKW
