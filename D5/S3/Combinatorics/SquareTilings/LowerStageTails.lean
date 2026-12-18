/- GID: D5/S3/Combinatorics/SquareTilings/LowerStageTails
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower stage tails for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerVertexSchedule

/-! Develop lower stage tails for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

private theorem exp_tail_le {num denom bound : ℝ} (hDenom : 0 < denom)
    (hQuot : bound * denom ≤ num) :
    2 * Real.exp (-(num / denom)) ≤ 2 * Real.exp (-bound) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hDenom).mpr hQuot))

theorem degreeTail_le_exp (q : StageParameters) {bound : ℝ}
    (hp : 0 ≤ q.p) (hCodegree : 0 < q.codegree)
    (hDeviation : 0 < q.degreeDeviation)
    (hDeviationCap : q.degreeDeviation ≤ q.maxDegree)
    (hMean : q.p * q.maxDegree ≤ 2) (hBound : 0 ≤ bound)
    (hSquare : bound * (400 * q.codegree * q.maxDegree) ≤ q.degreeDeviation ^ 2) :
    q.degreeTail ≤ 2 * Real.exp (-bound) := by
  unfold StageParameters.degreeTail
  have hc : 0 < (q.codegree : ℝ) := by exact_mod_cast hCodegree
  have hm : 0 ≤ (q.maxDegree : ℝ) := by positivity
  apply exp_tail_le (by positivity)
  apply le_trans _ hSquare
  apply mul_le_mul_of_nonneg_left _ hBound
  have hFirst := mul_le_mul_of_nonneg_right hMean
    (show 0 ≤ 192 * (q.codegree : ℝ) * q.maxDegree by positivity)
  have hSecond := mul_le_mul_of_nonneg_right hDeviationCap
    (show 0 ≤ 8 * (q.codegree : ℝ) by positivity)
  nlinarith only [hFirst, hSecond, mul_nonneg hc.le hm]

theorem markTail_le_exp (q : StageParameters) (edges : ℕ) {mean bound : ℝ}
    (hp : 0 ≤ q.p) (hDeviation : 0 < q.markDeviation)
    (hMean : q.p * edges ≤ mean) (hBound : 0 ≤ bound)
    (hSquare : bound * (4 * mean + 2 * q.markDeviation) ≤ q.markDeviation ^ 2) :
    q.markTail edges ≤ 2 * Real.exp (-bound) := by
  unfold StageParameters.markTail
  apply exp_tail_le (by positivity)
  apply le_trans _ hSquare
  apply mul_le_mul_of_nonneg_left _ hBound
  linarith only [hMean]

theorem collisionTail_le_exp (q : StageParameters) (edges : ℕ) {mean influence bound : ℝ}
    (hp : 0 ≤ q.p) (hDeviation : 0 < q.collisionDeviation)
    (hMean : q.p * edges ≤ mean)
    (hInfluence : (1 + (4 * q.maxDegree : ℕ) : ℝ) ≤ influence) (hBound : 0 ≤ bound)
    (hSquare : bound * (4 * (mean * influence ^ 2) + 2 * q.collisionDeviation * influence)
      ≤ q.collisionDeviation ^ 2) :
    q.collisionTail edges ≤ 2 * Real.exp (-bound) := by
  unfold StageParameters.collisionTail
  let cap : ℝ := 1 + (4 * q.maxDegree : ℕ)
  change 2 * Real.exp (-(q.collisionDeviation ^ 2 /
    (4 * (q.p * ((edges : ℝ) * cap^2)) + 2 * q.collisionDeviation * cap))) ≤ _
  have hCap : 0 ≤ cap := by dsimp [cap]; positivity
  have hInfl : 0 ≤ influence := hCap.trans hInfluence
  have hMeanNonneg : 0 ≤ mean := (by positivity : 0 ≤ q.p * (edges : ℝ)).trans hMean
  apply exp_tail_le (by positivity)
  apply le_trans _ hSquare
  apply mul_le_mul_of_nonneg_left _ hBound
  have hFirst : q.p * (edges * cap^2) ≤ mean * influence^2 := by
    rw [← mul_assoc]
    exact mul_le_mul hMean (pow_le_pow_left₀ hCap hInfluence _) (by positivity) hMeanNonneg
  have hSecond := mul_le_mul_of_nonneg_left (show cap ≤ influence from hInfluence) hDeviation.le
  linarith only [hFirst, hSecond,
    show 2 * q.collisionDeviation * cap = 2 * (q.collisionDeviation * cap) by ring,
    show 2 * q.collisionDeviation * influence = 2 * (q.collisionDeviation * influence) by ring]

theorem stage_degree_local_bound (q : StageParameters) {exponent : ℝ}
    (hTail : q.degreeTail ≤ 2 * Real.exp (-exponent))
    (hX : 4 * Real.exp (-exponent) ≤ 1)
    (hSmall : 4 * Real.exp (-exponent) * (48 * q.maxDegree ^ 3 : ℕ) ≤ 1 / 2) :
    q.degreeTail ≤ (4 * Real.exp (-exponent)) *
      (1 - 4 * Real.exp (-exponent)) ^ (48 * q.maxDegree ^ 3) := by
  let x := 4 * Real.exp (-exponent)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hPow : 1 / 2 ≤ (1 - x) ^ (48 * q.maxDegree ^ 3) := by
    have h := one_add_mul_le_pow (show -2 ≤ -x by linarith only [hX])
      (48 * q.maxDegree ^ 3)
    rw [sub_eq_add_neg]
    dsimp [x] at h ⊢
    linarith only [h, hSmall]
  calc
    q.degreeTail ≤ 2 * Real.exp (-exponent) := hTail
    _ = x * (1 / 2) := by dsimp [x]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow hx

theorem stage_mass_lower (q : StageParameters) (edges total : ℕ) {x exponent : ℝ}
    (hx : 0 ≤ x) (hxHalf : x ≤ 1 / 2)
    (hMarked : q.markTail edges ≤ 2 * Real.exp (-exponent))
    (hCollision : q.collisionTail edges ≤ 2 * Real.exp (-exponent))
    (hSeparation : 8 ≤ Real.exp (exponent - 2 * x * total)) :
    Real.exp (-2 * x * total) / 2 ≤
      (1 - x)^total - q.markTail edges - q.collisionTail edges := by
  have hPos : 0 < 1 - x := by linarith only [hxHalf]
  have hLog : -2 * x ≤ Real.log (1 - x) := by
    apply le_trans _ (log_one_sub_interval (show x < 1 by linarith only [hxHalf])).1
    apply (le_div_iff₀ hPos).mpr
    have h := mul_nonneg hx (show 0 ≤ 1 - 2*x by linarith only [hxHalf])
    nlinarith only [h]
  have hPower : Real.exp (-2 * x * total) ≤ (1 - x)^total := by
    rw [← Real.exp_log hPos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm (total : ℝ)] using
      mul_le_mul_of_nonneg_right hLog (show 0 ≤ (total : ℝ) by positivity)
  have hErr := mul_le_mul_of_nonneg_right hSeparation (Real.exp_nonneg (-exponent))
  rw [← Real.exp_add, show exponent - 2 * x * total + -exponent = -2 * x * total by ring]
    at hErr
  linarith only [hPower, hErr, hMarked, hCollision]


end GKWSquareStage

end GKW
