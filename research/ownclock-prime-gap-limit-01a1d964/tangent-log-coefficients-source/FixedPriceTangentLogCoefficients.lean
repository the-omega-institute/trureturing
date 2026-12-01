/- GID: D5/S3/Arith/Robin/PriceRecord/FixedPriceTangentLogCoefficients
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/PriceRecord/FixedPriceTangentLogCoefficients
   mirror-E: none(waiver:elementary-asymptotic-analysis)
   anchors: []
   utility: none
   digest: The first two logarithmic coefficients of the exact prime-prefix tangent gap. -/

import D5.S3.Arith.Robin.PriceRecord.ActualTwoFourCutoffCurvature
import D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentCorrection
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentLogCoefficients

open Filter Real
open scoped Topology
open D5.S3.Arith.GoldenResource.ActualReserve.HarmonicReference (referencePrice)
open ActualTwoFourCutoffCurvature (normalized_gain_bounds scaled_root_error η)
open FixedLayerFiniteActivation (fixedPriceMinimum)
open FixedLayerShrinkingPrimeRoster (root_atTop root_ratio)
open FixedPriceTangentCorrection (fixed_price_tangent_correction_log_power_tendsto)
open FixedSupportIntegerActivationEnvelope (integerInfimum)
open HigherLayerClampedCutoff (cutoff cutoff_spec)
open HigherLayerLogSlope (gain gain_pos)
open RealInfimumPrimeBoundary
  (prefixH prefixEll prefixPrice prefixH_atTop prefixEll_atTop eventual_prefix_domains)

/-- The second logarithmic coefficient of the scaled tangent gap on the
literal prime prefix is `(log 2)^2`. -/
theorem fixed_price_tangent_correction_second_log_coefficient_tendsto :
    Tendsto (fun P : ℕ =>
      let H := prefixH P
      let L := log H
      let V := fixedPriceMinimum (Nat.primesLE P) (prefixPrice P)
      let I := integerInfimum (Nat.primesLE P)
      L ^ 2 * (H * L * (V - I) - 1 - (1 - log 2) / L)) atTop (𝓝 (log (2 : ℝ) ^ 2)) := by
  let L := prefixEll
  let U (P : ℕ) : ℝ := cutoff 2 (prefixPrice P)
  let w (P : ℕ) : ℝ := U P ^ 2 / (2 * prefixH P)
  let G (P : ℕ) : ℝ := gain 2 (U P) * U P ^ 2
  let c : ℝ := log 2
  let A (P : ℕ) : ℝ := L P * (w P - 1)
  have hprice (P : ℕ) : referencePrice (prefixH P) = prefixPrice P := rfl
  have hUtop : Tendsto U atTop atTop := by
    simpa only [U, Function.comp_def, hprice] using
      (root_atTop (j := 2) (by decide)).comp prefixH_atTop
  have hU : Tendsto (fun P => U P / sqrt (prefixH P)) atTop (𝓝 (sqrt 2)) := by
    simpa only [U, Function.comp_def, hprice, sqrt_eq_rpow, one_div, Nat.cast_ofNat] using
      (root_ratio (j := 2) (by decide)).comp prefixH_atTop
  have hw : Tendsto w atTop (𝓝 1) := by
    have h := (hU.pow 2).div_const 2
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self (by norm_num : (2 : ℝ) ≠ 0)] at h
    apply h.congr'
    filter_upwards [prefixH_atTop.eventually_gt_atTop 0] with P hH
    change (U P / sqrt (prefixH P)) ^ 2 / 2 = w P
    simp only [w, div_pow, sq_sqrt hH.le, div_div, mul_comm (prefixH P) (2 : ℝ)]
  have hwpos : ∀ᶠ P : ℕ in atTop, 0 < w P :=
    hw.eventually (eventually_gt_nhds zero_lt_one)

  have hGain (n : ℕ) : Tendsto (fun P => L P ^ n * (G P - 1)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun P => L P ^ n * log (G P)) atTop (𝓝 0) := by
      simpa only [L, prefixEll, G, U, η, Function.comp_def, hprice] using
        (scaled_root_error (j := 2) (by decide) n).comp prefixH_atTop
    have hbounds : ∀ᶠ P : ℕ in atTop,
        L P ^ n * log (G P) ≤ L P ^ n * (G P - 1) ∧ L P ^ n * (G P - 1) ≤ 0 := by
      filter_upwards [hUtop.eventually_ge_atTop 2, prefixEll_atTop.eventually_ge_atTop 0]
        with P hU₂ hL
      have hUpos : 0 < U P := lt_of_lt_of_le (by norm_num) hU₂
      have hGpos : 0 < G P :=
        mul_pos (gain_pos hUpos (by decide : 1 ≤ (2 : ℕ))) (pow_pos hUpos 2)
      have hGle : G P ≤ 1 := (normalized_gain_bounds (j := 2) (by decide) hU₂).2.1
      exact ⟨mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hGpos) (pow_nonneg hL n),
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hL n) (sub_nonpos.mpr hGle)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog tendsto_const_nhds
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

  have hEquation : ∀ᶠ P : ℕ in atTop, w P * (1 + log (2 * w P) / L P) = G P := by
    filter_upwards [hUtop.eventually_gt_atTop 2, eventual_prefix_domains,
      prefixH_atTop.eventually_gt_atTop 1] with P hU₂ hd hH
    have hHpos : 0 < prefixH P := zero_lt_one.trans hH
    have hLpos : 0 < L P := log_pos hH
    have hUpos : 0 < U P := (by norm_num : (0 : ℝ) < 2).trans hU₂
    have hlogU : 0 < log (U P) := log_pos ((by norm_num : (1 : ℝ) < 2).trans hU₂)
    have hroot := (cutoff_spec (j := 2) (by decide) hd.2.2.2.1).2.2.1 hU₂
    change gain 2 (U P) / log (U P) = 1 / (prefixH P * L P) at hroot
    have hgain : gain 2 (U P) = log (U P) / (prefixH P * L P) := by
      calc
        _ = (1 / (prefixH P * L P)) * log (U P) := (div_eq_iff hlogU.ne').mp hroot
        _ = _ := by ring
    have htwice : 2 * w P = U P ^ 2 / prefixH P := by
      dsimp only [w]
      field_simp [hHpos.ne'] <;> ring
    have hlog : log (2 * w P) = 2 * log (U P) - L P := by
      simp only [htwice, log_div (pow_ne_zero 2 hUpos.ne') hHpos.ne', log_pow,
        Nat.cast_ofNat, L, prefixEll]
    rw [hlog]
    dsimp only [w, G]
    rw [hgain]
    field_simp [hHpos.ne', hLpos.ne'] <;> ring

  have hIdentity : ∀ᶠ P : ℕ in atTop,
      A P = L P * (G P - 1) - w P * log (2 * w P) := by
    filter_upwards [hEquation, prefixEll_atTop.eventually_ne_atTop 0] with P he hL
    have hLne : L P ≠ 0 := hL
    calc
      A P = L P * (w P * (1 + log (2 * w P) / L P) - 1) - w P * log (2 * w P) := by
        dsimp only [A]
        field_simp [hLne] <;> ring
      _ = _ := by rw [he]
  have hlog2w : Tendsto (fun P => log (2 * w P)) atTop (𝓝 c) := by
    simpa only [mul_one, c] using ((hw.const_mul 2).log (by norm_num : 2 * (1 : ℝ) ≠ 0))
  have hA : Tendsto A atTop (𝓝 (-c)) := by
    have h := (hGain 1).sub (hw.mul hlog2w)
    simp only [pow_one, zero_sub, one_mul] at h
    exact h.congr' (hIdentity.mono fun _ he => he.symm)

  -- Multiplying the two log bounds by w * L traps the scaled log between A and w * A.
  have hWlog : Tendsto (fun P => w P * L P * log (w P)) atTop (𝓝 (-c)) := by
    have hUpper : Tendsto (fun P => w P * A P) atTop (𝓝 (-c)) := by
      simpa only [one_mul] using hw.mul hA
    have hbounds : ∀ᶠ P : ℕ in atTop, A P ≤ w P * L P * log (w P) ∧
        w P * L P * log (w P) ≤ w P * A P := by
      filter_upwards [hwpos, prefixEll_atTop.eventually_gt_atTop 0] with P hwP hLP
      have hpos : 0 ≤ w P * L P := mul_nonneg hwP.le hLP.le
      have hlower : A P = (w P * L P) * (1 - (w P)⁻¹) := by
        dsimp only [A]
        field_simp [hwP.ne'] <;> ring
      have hupper : (w P * L P) * (w P - 1) = w P * A P := mul_assoc _ _ _
      exact ⟨hlower.le.trans (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hwP) hpos),
        (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hwP) hpos).trans_eq hupper⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hUpper
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have hAsecond : Tendsto (fun P => L P * (A P + c)) atTop (𝓝 (c + c ^ 2)) := by
    have h := ((hGain 2).sub (hA.const_mul c)).sub hWlog
    have hlimit : (0 : ℝ) - c * (-c) - (-c) = c + c ^ 2 := by ring
    rw [hlimit] at h
    apply h.congr'
    filter_upwards [hIdentity, hwpos] with P he hwP
    have hlog : log (2 * w P) = c + log (w P) :=
      log_mul (by norm_num : (2 : ℝ) ≠ 0) hwP.ne'
    rw [hlog] at he
    change L P ^ 2 * (G P - 1) - c * A P - w P * L P * log (w P) = L P * (A P + c)
    calc
      _ = L P * (L P * (G P - 1) - w P * (c + log (w P))) +
          c * (L P * w P - A P) := by ring
      _ = _ := by rw [← he]; dsimp only [A]; ring

  let T (P : ℕ) : ℝ := prefixH P * L P *
    (fixedPriceMinimum (Nat.primesLE P) (prefixPrice P) - integerInfimum (Nat.primesLE P))
  have hCompare : Tendsto (fun P => L P ^ 2 * (T P - (1 + 1 / L P) * w P)) atTop (𝓝 0) :=
    fixed_price_tangent_correction_log_power_tendsto 2
  -- The factor 1 + 1 / L contributes A at the second logarithmic order.
  have h := (hCompare.add hAsecond).add hA
  have hlimit : (0 : ℝ) + (c + c ^ 2) + (-c) = c ^ 2 := by ring
  rw [hlimit] at h
  change Tendsto (fun P => L P ^ 2 * (T P - 1 - (1 - c) / L P)) atTop (𝓝 (c ^ 2))
  apply h.congr'
  filter_upwards [prefixEll_atTop.eventually_ne_atTop 0] with P hL
  have hLne : L P ≠ 0 := hL
  change L P ^ 2 * (T P - (1 + 1 / L P) * w P) + L P * (A P + c) + A P =
    L P ^ 2 * (T P - 1 - (1 - c) / L P)
  dsimp only [A]
  field_simp [hLne] <;> ring

/-- The first logarithmic coefficient of the scaled tangent gap on the
literal prime prefix is `1 - log 2`. -/
theorem fixed_price_tangent_correction_first_log_coefficient_tendsto :
    Tendsto (fun P : ℕ =>
      let H := prefixH P
      let L := log H
      let V := fixedPriceMinimum (Nat.primesLE P) (prefixPrice P)
      let I := integerInfimum (Nat.primesLE P)
      L * (H * L * (V - I) - 1)) atTop (𝓝 (1 - log (2 : ℝ))) := by
  have h := (fixed_price_tangent_correction_second_log_coefficient_tendsto.div_atTop
    prefixEll_atTop).const_add (1 - log (2 : ℝ))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [prefixEll_atTop.eventually_ne_atTop 0] with P hL
  let L := prefixEll P
  let T := prefixH P * L *
    (fixedPriceMinimum (Nat.primesLE P) (prefixPrice P) - integerInfimum (Nat.primesLE P))
  change (1 - log 2) + L ^ 2 * (T - 1 - (1 - log 2) / L) / L = L * (T - 1)
  field_simp [show L ≠ 0 from hL] <;> ring

end D5.S3.Arith.Robin.PriceRecord.FixedPriceTangentLogCoefficients
