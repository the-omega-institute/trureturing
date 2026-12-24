/- GID: D5/S3/Combinatorics/SquareTilings/LowerSquareHistories
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower square histories for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerStageMass
import D5.S3.Combinatorics.SquareTilings.SquarePackings

/-! Develop lower square histories for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

noncomputable def squareSchedule (d remaining : ℕ) : StageParameters :=
  squareStage d (squareRounds d - remaining)

noncomputable def squareHistoryChoices (d : ℕ) (remaining : ℕ) (alive : Finset (GKWPoint 2 d)) :=
  availableStep (squareSchedule d (remaining + 1)) (squareVertices d) alive

noncomputable def squareHistoryStepWeight (d : ℕ) (remaining : ℕ) (alive : Finset (GKWPoint 2 d))
    (c : Finset (SquareEdge d)) : ℝ :=
  stageWeight (squareSchedule d (remaining + 1)) (squareVertices d) alive c

noncomputable def squareHistories (d : ℕ) :=
  admissibleHistories (squareHistoryChoices d) (updateAlive (squareVertices d))
    (squareRounds d) Finset.univ

noncomputable def squareHistoryValid (d remaining : ℕ) (alive : Finset (GKWPoint 2 d)) : Prop :=
  DegreeBand (squareVertices d) (squareSchedule d remaining) alive ∧
    squareSizeBand d (squareRounds d - remaining) alive.card

theorem squareHistory_start (d : ℕ) :
    squareHistoryValid d (squareRounds d) Finset.univ := by
  classical
  unfold squareHistoryValid squareSchedule
  rw [Nat.sub_self, Finset.card_univ, show Fintype.card (GKWPoint 2 d) = 2^d by simp [GKWPoint]]
  refine ⟨?_, squareSizeBand_zero d⟩
  intro v _
  have hCenter : (squareStage d 0).center = d.choose 2 := by
    simp [squareStage, squareDegreeRef]
  have hGap : (squareStage d 0).gap = 0 := by
    simp [squareStage, degreeGapEnvelope]
  have hEdges : (star (currentEdges (squareVertices d) Finset.univ) v).card =
      (star (squareVertices d) v).card := by
    change (star (fun i => squareVertices d (edgeIndex (remainingEdges (squareVertices d) Finset.univ) i).val) v).card = _
    rw [restrictedStar_card]
    simp [remainingEdges]
  rw [hEdges, squareVertices_degree, hCenter, hGap, StageParameters.maxDegree, hCenter, hGap]
  omega

theorem squareHistory_step {d : ℕ} (hLog : 2 ≤ Real.log (d : ℝ))
    (hDegree : ∀ i ≤ squareRounds d, 1 ≤ squareDegreeRef d i ∧
      0 < (squareStage d i).center ∧
      ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center)
    (hEnvelope : ∀ i ≤ squareRounds d, vertexMassEnvelope (squareMarkRate d) i ≤ 1 / 2)
    (hp : ∀ i ≤ squareRounds d, 0 ≤ (squareStage d i).p ∧ (squareStage d i).p ≤ 1)
    {remaining : ℕ} (hRemaining : remaining < squareRounds d)
    {alive : Finset (GKWPoint 2 d)} {c : Finset (SquareEdge d)}
    (hValid : squareHistoryValid d (remaining + 1) alive)
    (hChoice : c ∈ squareHistoryChoices d remaining alive) :
    squareHistoryValid d remaining (updateAlive (squareVertices d) alive c) := by
  let i := squareRounds d - (remaining + 1)
  have hi : i ≤ squareRounds d := Nat.sub_le _ _
  have hIndex : squareRounds d - remaining = i + 1 := by dsimp [i]; omega
  have hRate := squareMarkRate_le_half hLog
  have hGap := (hDegree i hi).2.2
  have hCenter := (hDegree i hi).2.1
  have hCast : ((squareStage d i).gap : ℝ) ≤ (squareStage d i).center :=
    hGap.trans (mul_le_of_le_one_left (by positivity) (hRate.trans (by norm_num)))
  have hGapNat : (squareStage d i).gap ≤ (squareStage d i).center := by exact_mod_cast hCast
  have hPair (v u : GKWPoint 2 d) (h : u ≠ v) :
      ((star (squareVertices d) v).filter fun e => u ∈ squareVertices d e).card ≤
        (squareStage d i).codegree :=
    (squareVertices_codegree d v u h).trans (Nat.sub_le _ _)
  change DegreeBand (squareVertices d) (squareStage d i) alive ∧
    squareSizeBand d i alive.card at hValid
  change c ∈ availableStep (squareStage d i) (squareVertices d) alive at hChoice
  unfold squareHistoryValid squareSchedule
  rw [hIndex]
  classical
  exact ⟨degreeBand_step _ _ _ _ _ hChoice (hp i hi).1 (hp i hi).2 (squareVertices_size d)
      hPair hValid.1 (squareStage_bridge d i hRate (hDegree i hi).1 hGapNat),
    squareSizeBand_step _ d i alive _ (squareVertices_size d) hRate hCenter hGap (hEnvelope i hi)
      hValid.1 hValid.2 (availableStep_nextCount _ _ _ _ hChoice (squareVertices_size d))⟩

set_option maxHeartbeats 450000 in
theorem squareHistory_eventually_weight_sum :
    ∀ᶠ d : ℕ in atTop, (squareStageMass d) ^ squareRounds d ≤
      ∑ h ∈ squareHistories d, historyWeight (squareHistoryStepWeight d)
        (updateAlive (squareVertices d)) Finset.univ h := by
  have hE := squareSizeEnvelope_end_limit.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [squareStage_eventually_degree, squareStage_eventually_local,
    squareStage_eventually_mass, hE] with d hDeg hLocal hMass hE
  obtain ⟨hd, hLog, hD⟩ := hDeg
  have hRate := squareMarkRate_le_half hLog
  have hp (i : ℕ) (hi : i ≤ squareRounds d) :
      0 ≤ (squareStage d i).p ∧ (squareStage d i).p ≤ 1 := by
    obtain ⟨hPos, hLe⟩ := squareStage_p_bounds (by omega : 1 < d) hRate (hD i hi).2.1
    exact ⟨hPos.le, hLe.trans (hRate.trans (by norm_num))⟩
  have hB (i : ℕ) (hi : i ≤ squareRounds d) :
      vertexMassEnvelope (squareMarkRate d) i ≤ 1 / 2 :=
    (squareSizeEnvelope_le_atEnd hi).trans hE
  classical
  unfold squareHistories
  have h := historyWeight_sum_lower (squareHistoryChoices d) (updateAlive (squareVertices d))
    (squareHistoryStepWeight d) (squareHistoryValid d) (fun _ => squareStageMass d)
    (squareRounds d) (fun _ _ => by unfold squareStageMass; positivity) ?_ ?_ ?_
    (squareRounds d) le_rfl Finset.univ (squareHistory_start d)
  · simpa only [Finset.prod_const, Finset.card_range] using h
  · intro j hj alive c hc
    let i := squareRounds d - (j + 1)
    exact stageWeight_nonneg (squareStage d i) (squareVertices d) alive c
      (hp i (Nat.sub_le _ _)).1 (hp i (Nat.sub_le _ _)).2
  · intro j hj alive c valid choice
    exact squareHistory_step hLog (fun i hi => ⟨(hD i hi).1, (hD i hi).2.1, (hD i hi).2.2.1⟩)
      hB hp hj valid choice
  · intro j hj alive valid
    let i := squareRounds d - (j + 1)
    let q := squareStage d i
    have hi : i ≤ squareRounds d := Nat.sub_le _ _
    have hPos : 0 < q.markDeviation := by
      change 0 < squareMarkRate d ^ 2 * squareVertexRef d i / 2
      have hR := squareMarkRate_pos (by omega : 1 < d)
      have hV : 0 < squareVertexRef d i := by unfold squareVertexRef; positivity
      positivity
    have hDev : 0 < q.degreeDeviation := by
      change 0 < (d : ℝ) ^ (9 / 5 : ℝ)
      exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _
    have hCodeg : 0 < q.codegree := by change 0 < d; omega
    exact (hMass i hi alive valid.1).trans
      (availableStep_mass q (squareVertices d) alive hLocal.1
        (hLocal.2.1.trans_lt (by norm_num)) (hp i hi).1 (hp i hi).2 hCodeg hDev hPos hPos
        (squareVertices_size d) (fun v hv => (valid.1 v hv).2)
        (fun v u h => (squareVertices_codegree d v u h).trans (Nat.sub_le _ _)) (hLocal.2.2 i hi).1 (hLocal.2.2 i hi).2)


end GKWSquareStage

end GKW
