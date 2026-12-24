/- GID: D5/S3/Combinatorics/SquareTilings/SquareHistoryPrice
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square history price for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerStageWeightRatio
import D5.S3.Combinatorics.SquareTilings.HistoryLabelMass

/-! Develop square history price for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

noncomputable def taggedLabelMass (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) (pi : ℕ → ℝ) : ℝ :=
  ∏ pair ∈ taggedHistory vertices (retainedStep vertices) alive history, pi pair.1

theorem taggedLabelMass_cons (vertices : Fin n → Finset V) (alive : Finset V)
    (choice : Finset (Fin n)) (tail : List (Finset (Fin n))) (pi : ℕ → ℝ) :
    taggedLabelMass vertices alive (choice :: tail) pi =
      pi tail.length ^ (retainedStep vertices alive choice).card *
        taggedLabelMass vertices (updateAlive vertices alive choice) tail pi := by
  classical
  unfold taggedLabelMass
  rw [taggedHistory, Finset.prod_union]
  · simp
  · apply Finset.disjoint_left.mpr
    intro pair hp ht
    have hEq := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    exact (ne_of_lt (taggedHistory_lt_length vertices (retainedStep vertices) _ _ ht)) hEq

theorem taggedLabelMass_nonneg (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) (pi : ℕ → ℝ) (hPi : ∀ i, 0 ≤ pi i) :
    0 ≤ taggedLabelMass vertices alive history pi :=
  Finset.prod_nonneg fun pair _ => hPi pair.1

theorem taggedLabelMass_eq_matching (vertices : Fin n → Finset V)
    (hNonempty : ∀ e, (vertices e).Nonempty) (alive : Finset V)
    (history : List (Finset (Fin n))) (stages : ℕ) (hStage : history.length = stages)
    (pi : ℕ → ℝ) :
    matchingLabelMass vertices alive history stages hStage (fun j => pi j) =
      taggedLabelMass vertices alive history pi := by
  classical
  let M := retainedHistory vertices alive history
  let f := labelsOnMatching vertices alive history M stages rfl hStage
  unfold matchingLabelMass taggedLabelMass
  refine Finset.prod_bij (i := fun e _ => ((f e).val, e.val)) ?_ ?_ ?_ ?_
  · intro e _
    exact (taggedRetained_eq_labels vertices hNonempty alive history M stages rfl hStage _ _).2
      ⟨e.property, rfl⟩
  · intro a _ b _ hab
    exact Subtype.ext (congrArg Prod.snd hab)
  · intro pair hPair
    obtain ⟨j, e⟩ := pair
    obtain ⟨he, hj⟩ := (taggedRetained_eq_labels vertices hNonempty alive history M stages rfl hStage j e).1 hPair
    exact ⟨⟨e, he⟩, Finset.mem_univ _, Prod.ext hj.symm rfl⟩
  · intro e _
    rfl

theorem retainedHistory_card_cons (vertices : Fin n → Finset V) (alive : Finset V)
    (choice : Finset (Fin n)) (tail : List (Finset (Fin n)))
    (hNonempty : ∀ e, (vertices e).Nonempty) :
    (retainedHistory vertices alive (choice :: tail)).card =
      (retainedStep vertices alive choice).card +
        (retainedHistory vertices (updateAlive vertices alive choice) tail).card := by
  classical
  rw [retainedHistory, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro e hs ht
  obtain ⟨v, hv⟩ := hNonempty e
  exact Finset.disjoint_left.mp (retainedStep_disjoint_next vertices alive choice hs) hv
    (retainedHistory_vertices_subset vertices _ tail e ht hv)

structure SquareLowerConditions (d : ℕ) : Prop where
  dimension : 2 ≤ d
  logDimension : 2 ≤ Real.log (d : ℝ)
  degree : ∀ i ≤ squareRounds d, 1 ≤ squareDegreeRef d i ∧
    0 < (squareStage d i).center ∧
    ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center ∧
    squareDegreeDeviation d ≤ (squareStage d i).center
  envelope : ∀ i ≤ squareRounds d, vertexMassEnvelope (squareMarkRate d) i ≤ 1 / 2

theorem squareLower_eventually_conditions : ∀ᶠ d : ℕ in atTop, SquareLowerConditions d := by
  have hE := squareSizeEnvelope_end_limit.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [squareStage_eventually_degree, hE] with d hDeg hE
  obtain ⟨hd, hLog, hD⟩ := hDeg
  exact ⟨hd, hLog, fun i hi => ⟨(hD i hi).1, (hD i hi).2.1, (hD i hi).2.2.1, (hD i hi).2.2.2.1⟩,
    fun i hi => (squareSizeEnvelope_le_atEnd hi).trans hE⟩

theorem SquareLowerConditions.advance {d j : ℕ} (cond : SquareLowerConditions d)
    (hj : j < squareRounds d) {alive : Finset (GKWPoint 2 d)} {choice : Finset (SquareEdge d)}
    (hv : squareHistoryValid d (j + 1) alive) (hc : choice ∈ squareHistoryChoices d j alive) :
    squareHistoryValid d j (updateAlive (squareVertices d) alive choice) := by
  have hd : 1 < d := Nat.lt_of_succ_le cond.dimension
  have hr := squareMarkRate_le_half cond.logDimension
  apply squareHistory_step cond.logDimension
    (fun i hi => ⟨(cond.degree i hi).1, (cond.degree i hi).2.1, (cond.degree i hi).2.2.1⟩)
    cond.envelope _ hj hv hc
  intro i hi
  obtain ⟨hPos, hLe⟩ := squareStage_p_bounds hd hr (cond.degree i hi).2.1
  exact ⟨hPos.le, hLe.trans (hr.trans (by norm_num))⟩

noncomputable def squareDropBudget (d : ℕ) : ℝ :=
  4 * squareMarkRate d ^ 2 * (2 : ℝ)^d

set_option maxHeartbeats 1200000 in
theorem squareHistory_control {d j : ℕ} (cond : SquareLowerConditions d)
    (hj : j ≤ squareRounds d) (alive : Finset (GKWPoint 2 d)) (history : List (Finset (SquareEdge d)))
    (hv : squareHistoryValid d j alive)
    (hHist : history ∈ admissibleHistories (squareHistoryChoices d) (updateAlive (squareVertices d)) j alive) :
    squareHistoryValid d 0 (finalAlive (squareVertices d) alive history) ∧
    ((totalDiscarded (squareVertices d) alive history : ℕ) : ℝ) ≤ j * squareDropBudget d ∧
    historyWeight (squareHistoryStepWeight d) (updateAlive (squareVertices d)) alive history ≤
      Real.exp (-(squareLogGain d) * (retainedHistory (squareVertices d) alive history).card +
        squareMomentBudget d * squareMomentPotential (squareDecay d) (squareRounds d - j) +
        j * squareMarkErrorBudget d) * taggedLabelMass (squareVertices d) alive history (squareLabel d) := by
  have hd : 1 < d := Nat.lt_of_succ_le cond.dimension
  have hr := squareMarkRate_le_half cond.logDimension
  have hM : 0 ≤ squareMomentBudget d := by
    have hE := squareEnvelopeEnd_nonneg d
    have hR := (squareMarkRate_pos hd).le
    unfold squareMomentBudget squareMarkDensityUpper
    positivity
  have hDecay := squareDecay_bounds hd
  have hB (k : ℕ) : 0 ≤ squareMomentBudget d * squareMomentPotential (squareDecay d) k :=
    mul_nonneg hM (squareMomentPotential_nonneg hDecay.1.le hDecay.2.le _)
  classical
  induction j generalizing alive history with
  | zero =>
    have hnil : history = [] := by simpa [admissibleHistories] using hHist
    subst history
    refine ⟨hv, ?_, ?_⟩
    · simp [totalDiscarded]
    · simpa only [historyWeight, retainedHistory, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul,
        zero_add, Nat.sub_zero, add_zero, taggedLabelMass, taggedHistory, Finset.prod_empty, mul_one,
        Real.one_le_exp_iff] using hB (squareRounds d)
  | succ j ih =>
    have hj' : j < squareRounds d := by omega
    simp only [admissibleHistories, Finset.mem_biUnion, Finset.mem_map] at hHist
    obtain ⟨choice, hc, tail, hTail, rfl⟩ := hHist
    let next := updateAlive (squareVertices d) alive choice
    let i := squareRounds d - (j + 1)
    have hi : i ≤ squareRounds d := Nat.sub_le _ _
    have hi' : squareRounds d - j = i + 1 := by dsimp [i]; omega
    have hLen := admissibleHistories_length (squareHistoryChoices d) (updateAlive (squareVertices d)) j next hTail
    have hNext := cond.advance hj' hv hc
    obtain ⟨hFinal, hDrop, hTailPrice⟩ := ih hj'.le next tail hNext hTail
    have hcPos := (cond.degree i hi).2.1
    have hGap := (cond.degree i hi).2.2.1
    have hDev := (cond.degree i hi).2.2.2
    have hDropStep := squareStage_discard_upper hd hr hcPos hGap hv.1 hc
    have hMoment := squareStage_moment_le hd hcPos hGap hi hv.1 hv.2 hc
    have hStepPrice := squareStage_weight_le_label cond.dimension hr hcPos hDev hc
    have hStepNonneg := (stageWeight_pos (squareStage d i) (squareVertices d) alive choice
      (squareStage_p_bounds hd hr hcPos).1
      ((squareStage_p_bounds hd hr hcPos).2.trans_lt (hr.trans_lt (by norm_num)))).le
    have hTagNonneg := taggedLabelMass_nonneg (squareVertices d) next tail (squareLabel d)
      (fun _ => (squareLabel_pos hd).le)
    have hTailNonneg : 0 ≤ Real.exp (-(squareLogGain d) * (retainedHistory (squareVertices d) next tail).card +
        squareMomentBudget d * squareMomentPotential (squareDecay d) (squareRounds d - j) +
        j * squareMarkErrorBudget d) * taggedLabelMass (squareVertices d) next tail (squareLabel d) :=
      mul_nonneg (Real.exp_nonneg _) hTagNonneg
    have hProduct := (mul_le_mul_of_nonneg_left hTailPrice hStepNonneg).trans
      (mul_le_mul_of_nonneg_right hStepPrice hTailNonneg)
    refine ⟨hFinal, ?_, ?_⟩
    · change (((choice \ retainedStep (squareVertices d) alive choice).card +
        totalDiscarded (squareVertices d) next tail : ℕ) : ℝ) ≤
          ((j + 1 : ℕ) : ℝ) * squareDropBudget d
      rw [Nat.cast_add, Nat.cast_succ]
      change _ ≤ squareDropBudget d at hDropStep
      linarith only [hDrop, hDropStep]
    · change squareHistoryStepWeight d tail.length alive choice *
        historyWeight (squareHistoryStepWeight d) (updateAlive (squareVertices d)) next tail ≤
        Real.exp (-(squareLogGain d) * (retainedHistory (squareVertices d) alive (choice :: tail)).card +
          squareMomentBudget d * squareMomentPotential (squareDecay d) i +
          ((j + 1 : ℕ) : ℝ) * squareMarkErrorBudget d) *
          taggedLabelMass (squareVertices d) alive (choice :: tail) (squareLabel d)
      rw [taggedLabelMass_cons, hLen,
        retainedHistory_card_cons _ _ _ _ (fun e => Finset.card_pos.mp (by rw [squareVertices_size]; decide)),
        Nat.cast_add, Nat.cast_succ]
      apply hProduct.trans
      rw [mul_mul_mul_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg (squareLabel_pos hd).le _) hTagNonneg)
      apply Real.exp_le_exp.mpr
      rw [hi']
      change _ ≤ -(squareLogGain d) * (((retainedStep (squareVertices d) alive choice).card : ℝ) +
        (retainedHistory (squareVertices d) next tail).card) +
        squareMomentBudget d * squareMomentPotential (squareDecay d) i +
        ((j : ℝ) + 1) * squareMarkErrorBudget d
      nlinarith only [hMoment]


end GKWSquareStage

end GKW
