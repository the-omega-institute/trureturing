/- GID: D5/S3/Combinatorics/SquareTilings/SquarePackingLower
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square packing lower for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.SquareHistoryPrice
import D5.S3.Combinatorics.SquareTilings.FiniteSquareBound

/-! Develop square packing lower for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

noncomputable def squareDiscardBound (d : ℕ) : ℕ :=
  ⌈(squareRounds d : ℝ) * squareDropBudget d⌉₊

noncomputable def squareHoleBudget (d : ℕ) : ℝ :=
  (1 + squareEnvelopeEnd d) / (Real.log (d : ℝ))^2 * (2 : ℝ)^d +
    4 * (squareRounds d : ℝ) * squareDropBudget d

noncomputable def squareHoleBound (d : ℕ) : ℕ := ⌈squareHoleBudget d⌉₊

noncomputable def squarePackingPrice (d : ℕ) : ℝ :=
  squareLogGain d * ((2 : ℝ)^d - squareHoleBudget d) / 4 -
    squareMomentBudget d - (squareRounds d : ℝ) * squareMarkErrorBudget d

noncomputable def squareDiscardChoices (d : ℕ) : ℕ :=
  (possibleDiscarded (Fintype.card {B : Set (GKWPoint 2 d) // gkwCube B 2})
    (squareRounds d) (squareDiscardBound d)).card

theorem squareHistory_length {d : ℕ} {history : List (Finset (SquareEdge d))}
    (h : history ∈ squareHistories d) : history.length = squareRounds d :=
  admissibleHistories_length (squareHistoryChoices d) (updateAlive (squareVertices d)) _ _ h

theorem squareVertexRef_at_end_le {d : ℕ} (hLog : 1 ≤ Real.log (d : ℝ)) :
    squareVertexRef d (squareRounds d) ≤ (2 : ℝ)^d / (Real.log (d : ℝ))^2 := by
  let s := Real.log (d : ℝ)
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hLog
  have hTime := (squareRounds_time hLog).1
  have hExp : Real.exp (-squareMarkRate d * squareRounds d) ≤ Real.exp (-(2 * Real.log s)) :=
    Real.exp_le_exp.mpr (by dsimp [s]; linarith only [hTime])
  have hExp' : Real.exp (-(2 * Real.log s)) = (s^2)⁻¹ := by
    rw [Real.exp_neg, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hs]
  rw [hExp'] at hExp
  change (2 : ℝ)^d * Real.exp (-squareMarkRate d * squareRounds d) ≤ _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hExp (by positivity)

theorem squareHistory_few_holes {d : ℕ} (cond : SquareLowerConditions d)
    {history : List (Finset (SquareEdge d))} (h : history ∈ squareHistories d) :
    ((finalAlive (squareVertices d) Finset.univ history).card : ℝ) +
      4 * (totalDiscarded (squareVertices d) Finset.univ history : ℝ) ≤ squareHoleBudget d := by
  obtain ⟨hFinal, hDiscard, _⟩ := squareHistory_control cond le_rfl Finset.univ history
    (squareHistory_start d) h
  have hSize := squareStage_size_upper hFinal.2 (Nat.sub_le (squareRounds d) 0)
  rw [Nat.sub_zero] at hSize
  have hLog : 1 ≤ Real.log (d : ℝ) := by linarith only [cond.logDimension]
  have hEnvelope : 0 ≤ 1 + squareEnvelopeEnd d := by
    have hE := squareEnvelopeEnd_nonneg d
    linarith
  have hV := mul_le_mul_of_nonneg_left (squareVertexRef_at_end_le hLog) hEnvelope
  unfold squareHoleBudget
  rw [div_mul_eq_mul_div, mul_div_assoc]
  nlinarith only [hSize, hV, hDiscard]

theorem squareHistory_retained_card_lower {d : ℕ} (cond : SquareLowerConditions d)
    {history : List (Finset (SquareEdge d))} (h : history ∈ squareHistories d) :
    ((2 : ℝ)^d - squareHoleBudget d) / 4 ≤
      ((retainedHistory (squareVertices d) Finset.univ history).card : ℝ) := by
  classical
  let M := retainedHistory (squareVertices d) Finset.univ history
  let covered := M.biUnion (squareVertices d)
  have hCov : covered.card ≤ 4 * M.card :=
    (Finset.card_biUnion_le_card_mul M (squareVertices d) 4 (fun e _ => (squareVertices_size d e).le)).trans_eq
      (Nat.mul_comm _ _)
  have hFin := retainedHistory_holes_le (squareVertices d) (squareVertices_size d) Finset.univ history
  change (Finset.univ \ covered).card ≤ _ at hFin
  have hAdd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ covered)
  rw [Finset.card_univ, show Fintype.card (GKWPoint 2 d) = 2^d by simp [GKWPoint]] at hAdd
  have hCov' : (covered.card : ℝ) ≤ 4 * (M.card : ℝ) := by exact_mod_cast hCov
  have hAdd' : ((Finset.univ \ covered).card : ℝ) + (covered.card : ℝ) = (2 : ℝ)^d := by
    exact_mod_cast hAdd
  have hFin' : ((Finset.univ \ covered).card : ℝ) ≤
      (finalAlive (squareVertices d) Finset.univ history).card +
        4 * (totalDiscarded (squareVertices d) Finset.univ history : ℝ) := by exact_mod_cast hFin
  linarith only [hCov', hAdd', hFin', squareHistory_few_holes cond h]

set_option maxHeartbeats 600000 in
theorem squarePackings_eventually_quantitative :
    ∀ᶠ d : ℕ in atTop, 0 ≤ squareLogGain d →
      (squareStageMass d) ^ squareRounds d ≤ Real.exp (-squarePackingPrice d) *
        ((historyPackings d (squareHistories d)).ncard : ℝ) * squareDiscardChoices d := by
  filter_upwards [squareLower_eventually_conditions, squareHistory_eventually_weight_sum]
    with d cond hMass
  intro hGain
  have hd : 1 < d := Nat.lt_of_succ_le cond.dimension
  refine hMass.trans ?_
  rw [historyPackings_card]
  unfold squareDiscardChoices
  apply retainedHistory_probability_bound (squareVertices d)
    (fun e => Finset.card_pos.mp (by rw [squareVertices_size]; decide)) Finset.univ
    (squareHistories d) (squareRounds d) (squareDiscardBound d)
    (fun _ hh => squareHistory_length hh) ?_ (fun j => squareLabel d j) (squareLabel_sum hd)
    (fun _ => (squareLabel_pos hd).le) _ _ (Real.exp_nonneg _) ?_
  · intro h hh
    have hDrop := (squareHistory_control cond le_rfl Finset.univ h (squareHistory_start d) hh).2.1
    unfold squareDiscardBound
    exact Nat.cast_le.mp (hDrop.trans (Nat.le_ceil _))
  · intro h hh
    have hPrice := (squareHistory_control cond le_rfl Finset.univ h (squareHistory_start d) hh).2.2
    rw [taggedLabelMass_eq_matching _ (fun e => Finset.card_pos.mp (by rw [squareVertices_size]; decide))]
    refine hPrice.trans (mul_le_mul_of_nonneg_right ?_ (taggedLabelMass_nonneg
      (squareVertices d) _ _ _ (fun _ => (squareLabel_pos hd).le)))
    apply Real.exp_le_exp.mpr
    have hR := mul_le_mul_of_nonneg_left (squareHistory_retained_card_lower cond hh) hGain
    rw [Nat.sub_self, show squareMomentPotential (squareDecay d) 0 = 1 by simp [squareMomentPotential]]
    unfold squarePackingPrice
    nlinarith only [hR]

theorem squarePackings_hole_sets {d : ℕ} (cond : SquareLowerConditions d) :
    ∀ P ∈ historyPackings d (squareHistories d), ∃ U ∈ gkwSmallHoleSets d (squareHoleBound d),
      P ∈ gkwPartitions 2 d {2} Uᶜ := by
  apply historyPackings_small_holes
  intro h hh
  unfold squareHoleBound
  apply Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
  push_cast
  exact squareHistory_few_holes cond hh


end GKWSquareStage

end GKW
