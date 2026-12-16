/- GID: D5/S3/Combinatorics/SquareTilings/LowerLabelSchedule
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower label schedule for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerStageStatistics

/-! Develop lower label schedule for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

noncomputable def squareDecay (d : ℕ) : ℝ := Real.exp (-squareMarkRate d)

noncomputable def squareLabel (d remaining : ℕ) : ℝ :=
  (1 - squareDecay d) * squareDecay d ^ (squareRounds d - (remaining + 1))

noncomputable def squareMomentPotential (q : ℝ) (i : ℕ) : ℝ :=
  (1 + (i : ℝ) * (1 - q)) * q^i

theorem squareMarkRate_limit : Tendsto squareMarkRate atTop (𝓝 0) := by
  change Tendsto (fun d : ℕ => (Real.log (d : ℝ))⁻¹ ^ 4) atTop (𝓝 0)
  simpa only [squareMarkRate, Function.comp_apply, zero_pow (by decide : (4 : ℕ) ≠ 0)] using
    (tendsto_inv_atTop_zero.comp squareLog_atTop).pow 4

theorem squareDecay_limit : Tendsto squareDecay atTop (𝓝 1) := by
  change Tendsto (fun d : ℕ => Real.exp (-squareMarkRate d)) atTop (𝓝 1)
  simpa [squareDecay, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp squareMarkRate_limit.neg

theorem squareDecay_bounds {d : ℕ} (hd : 1 < d) : 0 < squareDecay d ∧ squareDecay d < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (squareMarkRate_pos hd))⟩

theorem squareDecay_pow (d i : ℕ) : squareDecay d ^ i = Real.exp (-squareMarkRate d * i) := by
  unfold squareDecay
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem squareLabel_pos {d j : ℕ} (hd : 1 < d) : 0 < squareLabel d j := by
  unfold squareLabel
  exact mul_pos (sub_pos.mpr (squareDecay_bounds hd).2)
    (pow_pos (squareDecay_bounds hd).1 _)

theorem squareLabel_sum {d : ℕ} (hd : 1 < d) :
    ∑ j : Fin (squareRounds d), squareLabel d j ≤ 1 := by
  let T := squareRounds d
  let q := squareDecay d
  have hq : 0 ≤ q := (squareDecay_bounds hd).1.le
  rw [← Finset.sum_range]
  change ∑ j ∈ Finset.range T, (1 - q) * q^(T - (j+1)) ≤ 1
  have hReverse : ∑ j ∈ Finset.range T, (1 - q) * q^(T - (j+1)) =
      ∑ j ∈ Finset.range T, (1 - q) * q^j := by
    rw [← Finset.sum_range_reflect (fun j => (1 - q) * q^j) T]
    apply Finset.sum_congr rfl
    intro j _
    rw [show T - (j + 1) = T - 1 - j by omega]
  rw [hReverse, ← Finset.mul_sum, mul_comm (1 - q), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hq _)

theorem squareMomentPotential_step (q : ℝ) (i : ℕ) :
    squareMomentPotential q i - squareMomentPotential q (i + 1) =
      ((i : ℝ) + 1) * (1 - q)^2 * q^i := by
  simp only [squareMomentPotential, Nat.cast_succ, pow_succ]
  ring

theorem squareMomentPotential_nonneg {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (i : ℕ) :
    0 ≤ squareMomentPotential q i := by
  unfold squareMomentPotential
  exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq₁)))
    (pow_nonneg hq _)

theorem squareRate_div_one_sub_decay_le {d : ℕ} (hd : 1 < d) :
    squareMarkRate d / (1 - squareDecay d) ≤ 1 + squareMarkRate d := by
  let r := squareMarkRate d
  have hr : 0 < r := squareMarkRate_pos hd
  have hExp := Real.add_one_le_exp r
  apply (div_le_iff₀ (sub_pos.mpr (squareDecay_bounds hd).2)).2
  change r ≤ (1 + r) * (1 - Real.exp (-r))
  rw [Real.exp_neg]
  have h := (div_le_iff₀ (Real.exp_pos r)).2
    (show 1 + r ≤ 1 * Real.exp r by simpa [add_comm r] using hExp)
  rw [div_eq_mul_inv] at h
  nlinarith only [h]

theorem squareLog_label_to_rate {d j : ℕ} (hd : 1 < d) :
    -squareMarkRate d * (squareRounds d - (j + 1) : ℕ) - squareMarkRate d ≤
      Real.log (squareLabel d j) - Real.log (squareMarkRate d) := by
  let r := squareMarkRate d
  have hr : 0 < r := squareMarkRate_pos hd
  have hOne : 0 < 1 - squareDecay d := sub_pos.mpr (squareDecay_bounds hd).2
  have hExp : Real.exp (-r) ≤ (1 - squareDecay d) / r := by
    apply (le_div_iff₀ hr).2
    have hA : 1 + r ≤ Real.exp r := by simpa [add_comm r] using Real.add_one_le_exp r
    have hB := mul_le_mul_of_nonneg_right hA (Real.exp_nonneg (-r))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hB
    change Real.exp (-r) * r ≤ 1 - Real.exp (-r)
    nlinarith only [hB]
  have hLog := Real.log_le_log (Real.exp_pos _) hExp
  rw [Real.log_exp, Real.log_div hOne.ne' hr.ne'] at hLog
  rw [squareLabel, squareDecay_pow, Real.log_mul hOne.ne' (Real.exp_ne_zero _), Real.log_exp]
  linarith only [hLog]

theorem squareConditioningCost_limit :
    Tendsto (fun d : ℕ => (squareRounds d : ℝ) *
      (2 * squareLocalError d + Real.log 2 / (2 : ℝ)^d)) atTop (𝓝 0) := by
  have hInv : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hConst : Tendsto (fun d : ℕ => 3 * (8 + Real.log 2) * (d : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hInv.const_mul (3 * (8 + Real.log 2))
  apply tendsto_const_nhds.squeeze' hConst
  · exact Eventually.of_forall fun d => by unfold squareLocalError; positivity
  · filter_upwards [eventually_ge_atTop (2 : ℕ), squareLog_atTop.eventually_ge_atTop 1,
      square_eventually_pow_le_exp_sqrt 6 one_pos,
      square_eventually_pow_le_vertex_count 6 one_pos] with d hd hLog hE hN
    have hdPos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hLogD : Real.log (d : ℝ) ≤ d := by linarith only [Real.log_le_sub_one_of_pos hdPos]
    have hT := (squareRounds_le_log_pow hLog).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one hLog) hLogD 5) (by norm_num))
    have hExp : (d : ℝ)^6 ≤ Real.exp ((d : ℝ) ^ (1 / 2 : ℝ)) := by simpa using hE
    have hN' : (d : ℝ)^6 ≤ (2 : ℝ)^d := by simpa using hN
    have hA : 2 * squareLocalError d ≤ 8 / (d : ℝ)^6 := by
      rw [squareLocalError, Real.exp_neg]
      calc
        _ = 8 / Real.exp ((d : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hExp
    have hB := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      (by positivity : (0 : ℝ) < (d : ℝ)^6) hN'
    calc
      _ ≤ 3 * (d : ℝ)^5 * (8 / (d : ℝ)^6 + Real.log 2 / (d : ℝ)^6) := by
        exact mul_le_mul hT (add_le_add hA hB) (by unfold squareLocalError; positivity) (by positivity)
      _ = _ := by field_simp


end GKWSquareStage

end GKW
