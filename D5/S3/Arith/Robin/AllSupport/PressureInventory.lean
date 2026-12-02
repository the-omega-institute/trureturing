/- GID: D5/S3/Arith/Robin/AllSupport/PressureInventory
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/AllSupport/PressureInventory
   mirror-E: none(waiver:analytic-integral-identity)
   anchors: []
   utility: none
   digest: The pressure correction equals the tail of the actual excess Euler inventory. -/

import D5.S3.Arith.Robin.AllSupport.PressureTail
import D5.S3.Arith.Robin.EulerLayerRootCorrection

/-! The pressure integral transports the actual strict Euler inventory excess to the
Chebyshev tail at each pricing height. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology
open D5.S3.Arith.Robin.ActualTwoPriceDefect
open D5.S3.Arith.Robin.EulerLayerRootCorrection
open D5.S3.Arith.Robin.ActualRobinClockCovariance (activationDensity g_has_deriv_at)
open D5.S3.Arith.Robin.ThetaTailRobinWitness (theta_tail_mertens_robin)

namespace D5.S3.Arith.Robin.AllSupport

private def offset (x : ℝ) : ℝ :=
  x * price x - (eulerMascheroniConstant + log (log x))

private def excess (x : ℝ) : ℝ :=
  (clock x - Chebyshev.theta x) * weight x

private theorem weight_eq : weight = activationDensity := by
  funext t
  simp only [weight, activationDensity, add_comm]

private theorem offset_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt offset (-(x * weight x)) x := by
  have hx0 : 0 < x := by linarith
  have hp : HasDerivAt price (-weight x) x := by
    rw [weight_eq]
    change HasDerivAt (fun t => 1 / (t * log t)) _ x
    exact g_has_deriv_at hx
  have hlog : HasDerivAt (fun t => log (log t)) (price x) x := by
    simpa [price, one_div, div_eq_mul_inv, mul_inv_rev, mul_comm] using
      Real.hasDerivAt_log_log hx0.ne' hx.ne' (by linarith : x ≠ -1)
  have h := ((hasDerivAt_id x).mul hp).sub
    ((hasDerivAt_const x eulerMascheroniConstant).add hlog)
  exact h.congr_deriv (by simp [id_eq])

private theorem center_limit : Tendsto centeredPressure atTop (𝓝 0) := by
  have htail : Tendsto thetaTail atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have hsqrt : Tendsto (fun x : ℝ => 6 / sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have hdiv : Tendsto (fun x : ℝ => 4 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Tendsto (fun x : ℝ => -thetaTail x - (6 / sqrt x + 4 / x)) atTop (𝓝 0) := by
    simpa using htail.neg.sub (hsqrt.add hdiv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (by simpa using htail.neg)
  · filter_upwards [eventually_ge_atTop (10000 : ℝ)] with x hx
    linarith only [(centered_pressure_tail_bounds hx).2]
  · filter_upwards [eventually_ge_atTop (10000 : ℝ)] with x hx
    have hp : 0 ≤ primeCost x := by
      unfold primeCost
      apply Finset.sum_nonneg
      intro p hp
      apply le_min
      · unfold primePrice
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
        exact div_nonneg (log_nonneg hp1)
          (mul_nonneg (by linarith) (log_pos (by linarith : 1 < x)).le)
      · positivity
    linarith only [hp, (centered_pressure_tail_bounds hx).1]

private theorem inventory_root :
    Tendsto (fun t : ℝ => (clock t - Chebyshev.theta t) / sqrt t)
      atTop (𝓝 (sqrt 2)) := by
  have hstrict : Tendsto (fun t : ℝ => (clock t - Chebyshev.psi t) / sqrt t)
      atTop (𝓝 (sqrt 2 - 1)) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    obtain ⟨T, hT, h⟩ := strict_inventory_root_correction ε hε
    filter_upwards [eventually_ge_atTop T] with t ht
    have hp := price_pos (hT.trans_le ht)
    have hs := strictInteger_spec hp
    change |(log (strictInteger (price t) : ℝ) - Chebyshev.psi t) / sqrt t -
      (sqrt 2 - 1)| < ε
    exact h t ht _ hs.1 (fun q _ => hs.2.1 q)
  simpa only [sub_add_cancel, ← add_div, sub_add_sub_cancel] using
    hstrict.add psi_theta_root_limit

private theorem crop_weight {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn weight (uIcc a b) := by
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact (weight_continuousAt (ha.trans_le hx.1)).continuousWithinAt

private theorem excess_on_interval {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable excess volume a b := by
  have ha1 : 1 < a := by linarith
  have hb1 := ha1.trans_le hab
  have hθ : IntervalIntegrable (fun x => (Chebyshev.theta x - x) * weight x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    rw [weight_eq]
    exact (theta_tail_mertens_robin a ha).1.mono_set Ioc_subset_Ioi_self
  have htw : IntervalIntegrable (fun t => t * weight t) volume a b :=
    (continuous_id.continuousOn.mul (crop_weight ha1 hab)).intervalIntegrable
  refine ((clock_weight_integrable ha1 hb1).sub htw).sub hθ |>.congr ?_
  intro t _
  simp only [excess]
  ring

private theorem excess_integrable {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn excess (Ioi a) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (inventory_root.eventually (Metric.ball_mem_nhds (sqrt 2) (zero_lt_one : (0 : ℝ) < 1)))
  let B := max a (max T (exp 1))
  have hB : a ≤ B := le_max_left _ _
  have hB1 : 1 < B := by linarith
  have hBT : T ≤ B := (le_max_left T (exp 1)).trans (le_max_right a _)
  have hBe : exp 1 ≤ B := (le_max_right T (exp 1)).trans (le_max_right a _)
  have hclockMeas : AEStronglyMeasurable clock (volume.restrict (Ioi B)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioi
      (clock_monotone.mono (Ioi_subset_Ioi hB1.le))).aestronglyMeasurable
  have hthetaMeas : AEStronglyMeasurable Chebyshev.theta (volume.restrict (Ioi B)) :=
    Chebyshev.theta_mono.measurable.aestronglyMeasurable
  have hweight : ContinuousOn weight (Ioi B) := fun t ht =>
    (weight_continuousAt (hB1.trans ht)).continuousWithinAt
  have hweightMeas : AEStronglyMeasurable weight (volume.restrict (Ioi B)) :=
    hweight.aestronglyMeasurable measurableSet_Ioi
  have hmajor : IntegrableOn (fun t : ℝ => (2 * (sqrt 2 + 1)) * t ^ (-3 / 2 : ℝ))
      (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
      (show 0 < B by linarith)).const_mul _
  have hrest : IntegrableOn excess (Ioi B) := by
    change IntegrableOn (fun t => (clock t - Chebyshev.theta t) * weight t) (Ioi B)
    apply hmajor.mono' ((hclockMeas.sub hthetaMeas).mul hweightMeas)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 := hB1.trans ht
    have ht0 : 0 < t := by linarith
    have hsr := sqrt_pos.mpr ht0
    have hl := log_pos ht1
    have hl1 : 1 ≤ log t := by
      simpa using (log_le_log (exp_pos 1) (hBe.trans ht.le))
    have hw : 0 ≤ weight t := by
      unfold weight
      positivity
    have hw_upper : weight t ≤ 2 / t ^ 2 := by
      unfold weight
      rw [mul_comm (t ^ 2) (log t ^ 2), ← div_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl1)
        (show 0 ≤ 2 * log t + 1 by linarith)]
    have hs := hT t (hBT.trans ht.le)
    rw [Real.dist_eq] at hs
    have habs : |(clock t - Chebyshev.theta t) / sqrt t| ≤ sqrt 2 + 1 := by
      rw [abs_le]
      constructor <;> linarith only [(abs_lt.mp hs).1, (abs_lt.mp hs).2, sqrt_nonneg 2]
    have hs' := (div_le_iff₀ hsr).mp (by simpa only [abs_div, abs_of_pos hsr] using habs :
      |clock t - Chebyshev.theta t| / sqrt t ≤ sqrt 2 + 1)
    have hsquare : sqrt t / t ^ 2 = 1 / (t * sqrt t) := by
      field_simp [ht0.ne', hsr.ne']
      nlinarith only [sq_sqrt ht0.le]
    change ‖(clock t - Chebyshev.theta t) * weight t‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ ((sqrt 2 + 1) * sqrt t) * weight t :=
        mul_le_mul_of_nonneg_right hs' hw
      _ ≤ ((sqrt 2 + 1) * sqrt t) * (2 / t ^ 2) :=
        mul_le_mul_of_nonneg_left hw_upper (by positivity)
      _ = (2 * (sqrt 2 + 1)) * (sqrt t / t ^ 2) := by ring
      _ = _ := by
        rw [hsquare, show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num,
          rpow_neg ht0.le, rpow_add ht0, rpow_one, ← sqrt_eq_rpow, one_div]
  rw [← Ioc_union_Ioi_eq_Ioi hB, integrableOn_union]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp (excess_on_interval ha hB), hrest⟩

private theorem excess_finite {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, excess t) = centeredPressure b - centeredPressure a +
      (thetaTail b - thetaTail a) := by
  have ha1 : 1 < a := by linarith
  have hb1 := ha1.trans_le hab
  have hθ : IntervalIntegrable (fun x => (Chebyshev.theta x - x) * weight x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    rw [weight_eq]
    exact (theta_tail_mertens_robin a ha).1.mono_set Ioc_subset_Ioi_self
  have htw : IntervalIntegrable (fun t => t * weight t) volume a b :=
    (continuous_id.continuousOn.mul (crop_weight ha1 hab)).intervalIntegrable
  have hOffset : (∫ t in a..b, t * weight t) = offset a - offset b := by
    have hd : ∀ t ∈ uIcc a b, HasDerivAt offset (-(t * weight t)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact offset_deriv (ha1.trans_le ht.1)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd htw.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hTail : thetaTail a - thetaTail b =
      ∫ t in a..b, (Chebyshev.theta t - t) * weight t := by
    rw [weight_eq]
    exact intervalIntegral.integral_Ioi_sub_Ioi (theta_tail_mertens_robin a ha).1 hab
  calc
    (∫ t in a..b, excess t) = ∫ t in a..b,
        (clock t * weight t - t * weight t) - (Chebyshev.theta t - t) * weight t := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [excess]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub ((clock_weight_integrable ha1 hb1).sub htw) hθ,
        intervalIntegral.integral_sub (clock_weight_integrable ha1 hb1) htw,
        pressure_integral ha1 hb1, hOffset, ← hTail]
      unfold centeredPressure offset
      ring

/-- The exact difference between negative Chebyshev tail and actual pressure is
the activation-weighted tail of the actual clock excess. -/
theorem pressure_eq_theta_and_inventory_tails {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t => (clock t - Chebyshev.theta t) * weight t) (Ioi x) ∧
      centeredPressure x + thetaTail x =
        -(∫ t in Ioi x, (clock t - Chebyshev.theta t) * weight t) := by
  have hi := excess_integrable hx
  refine ⟨hi, ?_⟩
  have h1 := intervalIntegral_tendsto_integral_Ioi x hi tendsto_id
  have ht : Tendsto thetaTail atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have h2 : Tendsto
      (fun b => centeredPressure b - centeredPressure x + (thetaTail b - thetaTail x))
      atTop (𝓝 (-centeredPressure x - thetaTail x)) := by
    simpa only [sub_eq_add_neg, zero_add] using
      (center_limit.sub_const (centeredPressure x)).add (ht.sub_const (thetaTail x))
  have hEq := tendsto_nhds_unique h1 (h2.congr' (by
    filter_upwards [eventually_ge_atTop x] with b hb
    exact (excess_finite hx hb).symm))
  change centeredPressure x + thetaTail x = -(∫ t in Ioi x, excess t)
  linarith only [hEq]

end D5.S3.Arith.Robin.AllSupport
