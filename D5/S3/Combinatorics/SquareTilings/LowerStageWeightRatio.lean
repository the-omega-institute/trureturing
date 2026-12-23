/- GID: D5/S3/Combinatorics/SquareTilings/LowerStageWeightRatio
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower stage weight ratio for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerLabelSchedule

/-! Develop lower stage weight ratio for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

set_option maxHeartbeats 850000

noncomputable def squareLogGain (d : ℕ) : ℝ :=
  Real.log (d.choose 2) + 1 - 2 * squareMarkRate d - 2 / (d : ℝ)

noncomputable def squareMarkErrorBudget (d : ℕ) : ℝ :=
  squareMarkRate d ^ 2 * (2 : ℝ)^d / 2

noncomputable def squareMomentBudget (d : ℕ) : ℝ :=
  squareMarkDensityUpper d * (1 + squareMarkRate d)^2 * (2 : ℝ)^d

theorem squareStage_log_center {d i : ℕ} (hd : 2 ≤ d)
    (hc : 0 < (squareStage d i).center) (hDev : squareDegreeDeviation d ≤ (squareStage d i).center) :
    Real.log (d.choose 2) - 3 * squareMarkRate d * i - 2 / (d : ℝ) ≤
      Real.log (squareStage d i).center := by
  let D := squareDegreeRef d i
  let c : ℝ := (squareStage d i).center
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdPos : 0 < (d : ℝ) := by linarith only [hdR]
  have hcR : 0 < c := by dsimp [c]; exact_mod_cast hc
  have hDev' : (d : ℝ) ≤ squareDegreeDeviation d := by
    unfold squareDegreeDeviation
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hdR]) (by norm_num)
  have hD : 0 < D := hcR.trans_le (Nat.floor_le (by dsimp [D, squareDegreeRef]; positivity))
  have hDlow : (d : ℝ) ≤ D := (hDev'.trans hDev).trans (Nat.floor_le hD.le)
  have hFloor : D < c + 1 := Nat.lt_floor_add_one D
  have hMul : 1 ≤ D / (d : ℝ) := (le_div_iff₀ hdPos).2 (by simpa only [one_mul] using hDlow)
  have hFloorRatio : 1 - 1 / (d : ℝ) ≤ c / D := by
    apply (le_div_iff₀ hD).2
    rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith only [hFloor, hMul]
  have hInv : (1 : ℝ) / d ≤ 1 / 2 := by gcongr
  have hRatioPos : 0 < 1 - (1 : ℝ) / d := by linarith only [hInv]
  have hLog := Real.log_le_log hRatioPos hFloorRatio
  rw [Real.log_div hcR.ne' hD.ne'] at hLog
  have hLogLower : -2 / (d : ℝ) ≤ Real.log (1 - (1 : ℝ) / d) := by
    apply le_trans _ (log_one_sub_interval (show (1 : ℝ) / d < 1 by linarith only [hInv])).1
    apply (le_div_iff₀ hRatioPos).2
    have hNonneg := mul_nonneg (show 0 ≤ (1 : ℝ) / d by positivity)
      (show 0 ≤ 1 - 2 * ((1 : ℝ) / d) by linarith only [hInv])
    rw [neg_div, ← mul_one_div]
    nlinarith only [hNonneg]
  have hDLog : Real.log D = Real.log (d.choose 2) - 3 * squareMarkRate d * i := by
    have hChoose : (0 : ℝ) < d.choose 2 := by exact_mod_cast (Nat.choose_pos hd)
    unfold D squareDegreeRef
    rw [Real.log_mul hChoose.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  change _ ≤ Real.log c
  rw [hDLog] at hLog
  simpa only [add_comm, sub_eq_add_neg, neg_div] using (le_sub_iff_add_le.mp (hLogLower.trans hLog))

theorem squareStage_weight_le_label {d j : ℕ} (hd : 2 ≤ d)
    (hr : squareMarkRate d ≤ 1 / 2)
    {alive : Finset (GKWPoint 2 d)} {choice : Finset (SquareEdge d)}
    (hc : 0 < (squareSchedule d (j + 1)).center)
    (hDev : squareDegreeDeviation d ≤ (squareSchedule d (j + 1)).center)
    (hChoice : choice ∈ squareHistoryChoices d j alive) :
    squareHistoryStepWeight d j alive choice ≤
      Real.exp (-(squareLogGain d) * (retainedStep (squareVertices d) alive choice).card +
        4 * squareMarkRate d * (squareRounds d - (j + 1) : ℕ) *
          (retainedStep (squareVertices d) alive choice).card + squareMarkErrorBudget d) *
      squareLabel d j ^ (retainedStep (squareVertices d) alive choice).card := by
  let i := squareRounds d - (j + 1)
  let q := squareStage d i
  let rate := squareMarkRate d
  let kept := (retainedStep (squareVertices d) alive choice).card
  have hc' : 0 < q.center := hc
  have hd₁ : 1 < d := by omega
  have hp := (squareStage_p_bounds hd₁ hr hc').1
  have hPcap := (squareStage_p_bounds hd₁ hr hc').2
  have hp₁ : q.p < 1 := hPcap.trans_lt (hr.trans_lt (by norm_num))
  have hpInv : 1 ≤ q.p⁻¹ := by
    exact (one_le_inv₀ hp).2 hp₁.le
  have hLogP : 0 ≤ Real.log q.p⁻¹ := Real.log_nonneg hpInv
  change choice ∈ availableStep q (squareVertices d) alive at hChoice
  have hProb := stageWeight_negLog_lower q (squareVertices d) alive choice hChoice hp hp₁
  have hProbPos := stageWeight_pos q (squareVertices d) alive choice hp hp₁
  have hChoiceCard : (kept : ℝ) ≤ choice.card := by
    exact Nat.cast_le.mpr (Finset.card_le_card (retainedStep_subset_choice (squareVertices d) alive choice))
  have hN : 0 ≤ (2 : ℝ)^d := by positivity
  have hRef : squareVertexRef d i ≤ (2 : ℝ)^d := by
    unfold squareVertexRef
    apply mul_le_of_le_one_right hN
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (squareMarkRate_pos hd₁).le) (by positivity))
  have hError : q.markDeviation ≤ squareMarkErrorBudget d := by
    change rate^2 * squareVertexRef d i / 2 ≤ rate^2 * (2 : ℝ)^d / 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRef (sq_nonneg _)) (by norm_num)
  have hMark := (abs_le.mp (availableStep_mark_count hChoice)).2
  have hBound := mul_le_mul_of_nonneg_right hPcap (Nat.cast_nonneg (α := ℝ) choice.card)
  have hRatio : (kept : ℝ) * (Real.log q.p⁻¹ + 1 - rate) - squareMarkErrorBudget d ≤
      - Real.log (stageWeight q (squareVertices d) alive choice) := by
    have hCoeff : 0 ≤ Real.log q.p⁻¹ + 1 - rate := by linarith only [hLogP, hr]
    have hLow := mul_le_mul_of_nonneg_right hChoiceCard hCoeff
    nlinarith only [hProb, hMark, hBound, hError, hLow]
  have hL := squareStage_log_center hd hc' hDev
  have hLogInv : Real.log q.p⁻¹ = Real.log q.center - Real.log rate := by
    change Real.log (rate / (q.center : ℝ))⁻¹ = _
    have hCenter : (0 : ℝ) < q.center := Nat.cast_pos.mpr hc'
    rw [inv_div, Real.log_div hCenter.ne' (squareMarkRate_pos hd₁).ne']
  have hLabel := squareLog_label_to_rate (j := j) hd₁
  have hC : squareLogGain d - 4 * rate * i ≤
      Real.log q.p⁻¹ + 1 - rate + Real.log (squareLabel d j) := by
    unfold squareLogGain
    change _ ≤ _ + Real.log (squareLabel d j)
    rw [hLogInv]
    nlinarith only [hL, hLabel]
  have hC' := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) kept)
  have hLabelPos := squareLabel_pos (j := j) hd₁
  change stageWeight q (squareVertices d) alive choice ≤ _ *
    squareLabel d j ^ kept
  apply (Real.log_le_log_iff hProbPos (mul_pos (Real.exp_pos _) (pow_pos hLabelPos _))).1
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hLabelPos.ne'), Real.log_exp, Real.log_pow]
  change _ ≤ -(squareLogGain d) * kept + 4 * rate * i * kept + squareMarkErrorBudget d +
    kept * Real.log (squareLabel d j)
  nlinarith only [hRatio, hC']

theorem squareStage_moment_le {d i : ℕ} {alive : Finset (GKWPoint 2 d)} {choice : Finset (SquareEdge d)}
    (hd : 1 < d) (hc : 0 < (squareStage d i).center)
    (hg : ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center)
    (hi : i ≤ squareRounds d)
    (hDegree : DegreeBand (squareVertices d) (squareStage d i) alive)
    (hSize : squareSizeBand d i alive.card)
    (hChoice : choice ∈ availableStep (squareStage d i) (squareVertices d) alive) :
    4 * squareMarkRate d * i * ((retainedStep (squareVertices d) alive choice).card : ℝ) ≤
      squareMomentBudget d *
        (squareMomentPotential (squareDecay d) i - squareMomentPotential (squareDecay d) (i + 1)) := by
  let q := squareDecay d
  let r := squareMarkRate d
  let M := squareMarkDensityUpper d
  let N := (2 : ℝ)^d
  have hr := squareMarkRate_pos hd
  have hq := squareDecay_bounds hd
  have hM : 0 ≤ M := by dsimp [M, squareMarkDensityUpper]; positivity [squareEnvelopeEnd_nonneg d]
  have hRet : ((retainedStep (squareVertices d) alive choice).card : ℝ) ≤ choice.card := by
    exact Nat.cast_le.mpr (Finset.card_le_card (retainedStep_subset_choice (squareVertices d) alive choice))
  have hMark := hRet.trans (squareStage_mark_upper hd hc hg hi hDegree hSize hChoice)
  have hR := (div_le_iff₀ (sub_pos.mpr hq.2)).1 (squareRate_div_one_sub_decay_le hd)
  have hR2 := pow_le_pow_left₀ hr.le hR 2
  have hMoment := mul_le_mul_of_nonneg_left hMark (show 0 ≤ 4 * r * i by positivity)
  rw [squareMomentPotential_step]
  have hRef : squareVertexRef d i = N * q^i := by rw [squareDecay_pow]; rfl
  rw [hRef] at hMoment
  have hI : (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
  calc
    _ ≤ M * N * (i : ℝ) * r^2 * q^i := by nlinarith only [hMoment]
    _ ≤ M * N * ((i : ℝ) + 1) * ((1 + r) * (1 - q))^2 * q^i := by
      have hBase : 0 ≤ M * N := mul_nonneg hM (by dsimp [N]; positivity)
      have hFirst := mul_le_mul_of_nonneg_left hI hBase
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hFirst hR2 (sq_nonneg r)
          (mul_nonneg hBase (by positivity))) (pow_nonneg hq.1.le _)
    _ = _ := by
      change _ = M * (1 + r)^2 * N * (((i : ℝ) + 1) * (1 - q)^2 * q^i)
      ring


end GKWSquareStage

end GKW
