import D5.S3.Arith.GoldenResource.ActualReserve.HarmonicReference
import D5.S3.Arith.Robin.PriceRecord.ActualBalancedCutoff
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scalar limits for the actual prices in the second-layer crossing argument. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.SecondLayerCrossingPrice

open Filter
open scoped Topology
open D5.S3.Arith.GoldenResource.ActualReserve.HarmonicReference (referencePrice)
open D5.S3.Arith.Robin.PriceRecord.ActualBalancedCutoff (firstLayerPrice)

private theorem tendsto_div_self_add (a : ℝ) :
    Tendsto (fun x : ℝ => x / (x + a)) atTop (𝓝 1) := by
  have hshift : Tendsto (fun x : ℝ => x + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have hsmall : Tendsto (fun x : ℝ => a / (x + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hshift
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hshift.eventually_gt_atTop (0 : ℝ)] with x hx
  change 1 - a / (x + a) = x / (x + a)
  field_simp [hx.ne'] <;> ring

/-- At scale `x^2 * log x`, a fixed real shift changes the reference price by `a`. -/
theorem tendsto_scaled_referencePrice_sub_referencePrice_add (a : ℝ) :
    Tendsto (fun x : ℝ =>
      x ^ 2 * Real.log x * (referencePrice x - referencePrice (x + a)))
      atTop (𝓝 a) := by
  have hshift : Tendsto (fun x : ℝ => x + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have hlogShift : Tendsto (fun x : ℝ => Real.log (x + a)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift
  -- Expand the log increment as log (1 + a / x).
  have hlog : Tendsto (fun x : ℝ => x * (Real.log (x + a) - Real.log x)) atTop (𝓝 a) := by
    refine (Real.tendsto_mul_log_one_add_div_atTop a).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hshift.eventually_gt_atTop (0 : ℝ)]
      with x hx hy
    change x * Real.log (1 + a / x) = x * (Real.log (x + a) - Real.log x)
    have hratio : 1 + a / x = (x + a) / x := by
      rw [add_div, div_self hx.ne']
    rw [hratio, Real.log_div hy.ne' hx.ne']
  have hsmall := hlog.div_atTop hlogShift
  have h := (tendsto_div_self_add a).mul ((tendsto_const_nhds (x := a)).add hsmall)
  simp only [add_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hshift.eventually_gt_atTop (1 : ℝ)]
    with x hx hy
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1).trans hx
  have hy0 : 0 < x + a := (by norm_num : (0 : ℝ) < 1).trans hy
  change x / (x + a) * (a + x * (Real.log (x + a) - Real.log x) / Real.log (x + a)) =
    x ^ 2 * Real.log x * (referencePrice x - referencePrice (x + a))
  unfold referencePrice
  field_simp [hx0.ne', hy0.ne', (Real.log_pos hx).ne', (Real.log_pos hy).ne'] <;> ring

private theorem tendsto_scaled_unshifted_price_gap :
    Tendsto (fun x : ℝ => x ^ 2 * Real.log x * (referencePrice x - firstLayerPrice x))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hbound : Tendsto (fun x : ℝ => (1 / x) / (1 - 1 / x)) atTop (𝓝 0) := by
    simpa only [zero_div] using hinv.div hden (one_ne_zero : (1 : ℝ) ≠ 0)
  -- With v = 1 / x, the cubic Taylor remainder divided by v² is bounded by v / (1 - v).
  let remainder (x : ℝ) : ℝ :=
    (1 / x - Real.log (1 + 1 / x)) / (1 / x) ^ 2 - 1 / 2
  have herror : Tendsto (fun x : ℝ => |remainder x|) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun x => abs_nonneg (remainder x)) ?_ hbound
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1).trans hx
    let v : ℝ := 1 / x
    have hv0 : 0 < v := one_div_pos.mpr hx0
    have hv1 : v < 1 := (div_lt_iff₀ hx0).2 (by simpa only [one_mul] using hx)
    have htaylor := Real.abs_log_sub_add_sum_range_le (x := -v)
      (by simpa only [abs_neg, abs_of_pos hv0] using hv1) 2
    have hquadratic : |-v + v ^ 2 / 2 + Real.log (1 + v)| ≤ v ^ 3 / (1 - v) := by
      norm_num [Finset.sum_range_succ, sub_neg_eq_add, abs_neg, abs_of_pos hv0, neg_sq]
        at htaylor
      exact htaylor
    change |(v - Real.log (1 + v)) / v ^ 2 - 1 / 2| ≤ v / (1 - v)
    have hnormalize : (v - Real.log (1 + v)) / v ^ 2 - 1 / 2 =
        -(-v + v ^ 2 / 2 + Real.log (1 + v)) / v ^ 2 := by
      field_simp [hv0.ne'] <;> ring
    rw [hnormalize, abs_div, abs_neg, abs_of_pos (pow_pos hv0 2)]
    calc
      _ ≤ (v ^ 3 / (1 - v)) / v ^ 2 :=
        div_le_div_of_nonneg_right hquadratic (sq_nonneg v)
      _ = v / (1 - v) := by
        field_simp [hv0.ne', (sub_pos.mpr hv1).ne'] <;> ring
  have hrem : Tendsto remainder atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero] using herror
  have hnormalized : Tendsto
      (fun x : ℝ => (1 / x - Real.log (1 + 1 / x)) / (1 / x) ^ 2)
        atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [remainder, sub_add_cancel, zero_add] using hrem.add_const (1 / 2)
  refine hnormalized.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 1).trans hx
  change (1 / x - Real.log (1 + 1 / x)) / (1 / x) ^ 2 =
    x ^ 2 * Real.log x * (referencePrice x - firstLayerPrice x)
  unfold referencePrice firstLayerPrice
  field_simp [hx0.ne', (Real.log_pos hx).ne'] <;> ring

private theorem tendsto_scaled_price_gap_at_add (a : ℝ) :
    Tendsto (fun x : ℝ =>
      x ^ 2 * Real.log x * (referencePrice (x + a) - firstLayerPrice (x + a)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hshift : Tendsto (fun x : ℝ => x + a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have hlogShift : Tendsto (fun x : ℝ => Real.log (x + a)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift
  have hsmall := (Real.tendsto_log_comp_add_sub_log a).div_atTop hlogShift
  have hratio : Tendsto (fun x : ℝ => Real.log x / Real.log (x + a)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hshift.eventually_gt_atTop (1 : ℝ)] with x hx
    change 1 - (Real.log (x + a) - Real.log x) / Real.log (x + a) =
      Real.log x / Real.log (x + a)
    field_simp [(Real.log_pos hx).ne'] <;> ring
  have h := (((tendsto_div_self_add a).pow 2).mul hratio).mul
    (tendsto_scaled_unshifted_price_gap.comp hshift)
  simp only [one_pow, one_mul] at h
  refine h.congr' ?_
  filter_upwards [hshift.eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x + a := (by norm_num : (0 : ℝ) < 1).trans hx
  change (x / (x + a)) ^ 2 * (Real.log x / Real.log (x + a)) *
      ((x + a) ^ 2 * Real.log (x + a) *
        (referencePrice (x + a) - firstLayerPrice (x + a))) =
    x ^ 2 * Real.log x * (referencePrice (x + a) - firstLayerPrice (x + a))
  field_simp [hx0.ne', (Real.log_pos hx).ne'] <;> ring

/-- The fixed real shift in the first-layer price has the same scaled limit. -/
theorem tendsto_scaled_firstLayerPrice_sub_firstLayerPrice_add (a : ℝ) :
    Tendsto (fun x : ℝ =>
      x ^ 2 * Real.log x * (firstLayerPrice x - firstLayerPrice (x + a)))
      atTop (𝓝 a) := by
  have h := ((tendsto_scaled_referencePrice_sub_referencePrice_add a).sub
    tendsto_scaled_unshifted_price_gap).add (tendsto_scaled_price_gap_at_add a)
  simp only [sub_add_cancel] at h
  refine h.congr (fun x => ?_)
  dsimp only
  ring

/-- The actual price gap at the unit shift has scaled limit `3 / 2`. -/
theorem tendsto_scaled_referencePrice_sub_firstLayerPrice_add_one :
    Tendsto (fun x : ℝ =>
      x ^ 2 * Real.log x * (referencePrice x - firstLayerPrice (x + 1)))
      atTop (𝓝 (3 / 2 : ℝ)) := by
  -- Split the price gap at referencePrice (x + 1).
  have h := (tendsto_scaled_referencePrice_sub_referencePrice_add 1).add
    (tendsto_scaled_price_gap_at_add 1)
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
  refine h.congr (fun x => ?_)
  dsimp only
  ring

end D5.S3.Arith.Robin.PriceRecord.SecondLayerCrossingPrice
