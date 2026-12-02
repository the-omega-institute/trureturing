/- GID: D5/S3/Weil/ZeroData/CenteredLi/Smooth
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Smooth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The logarithmic smooth count contributes a vanishing square mean at square-root height. -/

import D5.S3.Weil.ZeroData.CenteredLi.Core
import D5.S3.Weil.ZeroData.CenteredLi.Density
import D5.S3.Weil.ZeroData.CenteredLi.Discrepancy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

private def logSquarePrimitive (c x : ℝ) : ℝ := x * ((Real.log x - c - 1) ^ 2 + 1)

private theorem logSquarePrimitive_zero_limit (c : ℝ) :
    Tendsto (logSquarePrimitive c) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hs : Tendsto (fun x : ℝ => x * Real.log x ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (2 : ℝ)
      (by norm_num : (-1 : ℝ) < 0)).tendsto_div_nhds_zero
    simpa only [Real.rpow_two, Real.rpow_neg_one, sq_abs, div_inv_eq_mul,
      mul_comm] using h
  have hl : Tendsto (fun x : ℝ => x * Real.log x) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [Real.rpow_one, mul_comm] using
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1)
  have hx : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hs.sub (hl.const_mul (2 * (c + 1)))).add
    (hx.const_mul ((c + 1) ^ 2 + 1))
  convert h using 1
  · funext x
    dsimp [logSquarePrimitive, Function.comp_def]
    ring
  · ring

private theorem logSquarePrimitive_continuousOn (c : ℝ) {U : ℝ} (hU : 0 < U) :
    ContinuousOn (logSquarePrimitive c) (Icc 0 U) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    have h : ContinuousWithinAt (logSquarePrimitive c) (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt, logSquarePrimitive, zero_mul] using
        logSquarePrimitive_zero_limit c
    apply h.insert.mono
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl h.symm)
    · exact Set.mem_insert_iff.mpr (Or.inr h)
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    apply ContinuousAt.continuousWithinAt
    unfold logSquarePrimitive
    fun_prop

private theorem logSquarePrimitive_hasDerivAt (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logSquarePrimitive c) ((Real.log t - c) ^ 2) t := by
  have h := (hasDerivAt_id t).mul
    (((((Real.hasDerivAt_log ht.ne').sub_const c).sub_const 1).pow 2).add_const 1)
  convert h using 1
  · rfl
  · dsimp only [id_eq, Pi.pow_apply]
    norm_num only [pow_one, one_mul]
    field_simp [ht.ne'] <;> ring

private theorem logSquare_intervalIntegrable (c : ℝ) {U : ℝ} (hU : 0 < U) :
    IntervalIntegrable (fun t => (Real.log t - c) ^ 2) volume 0 U := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hU.le]
  exact intervalIntegral.integrableOn_deriv_of_nonneg
    (logSquarePrimitive_continuousOn c hU)
    (fun t ht => logSquarePrimitive_hasDerivAt c ht.1) (fun t _ => sq_nonneg _)

private theorem integral_logSquare (c : ℝ) {U : ℝ} (hU : 0 < U) :
    (∫ t in 0..U, (Real.log t - c) ^ 2) = U * ((Real.log U - c - 1) ^ 2 + 1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hU.le
    (logSquarePrimitive_continuousOn c hU)
    (fun t ht => logSquarePrimitive_hasDerivAt c ht.1)
    (logSquare_intervalIntegrable c hU)]
  simp [logSquarePrimitive]

theorem mainDensity_square_intervalIntegrable {U : ℝ} (hU : 0 < U) :
    IntervalIntegrable (fun t => mainDensity t ^ 2) volume 0 U := by
  have h := (logSquare_intervalIntegrable (Real.log (2 * Real.pi)) hU).div_const
    ((2 * Real.pi) ^ 2)
  apply h.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le hU.le] at ht
  simp only [mainDensity,
    Real.log_div ht.1.ne' (by positivity : 2 * Real.pi ≠ 0), div_pow]

theorem integral_mainDensity_square {U : ℝ} (hU : 0 < U) :
    (∫ t in 0..U, mainDensity t ^ 2) =
      U / (4 * Real.pi ^ 2) * ((Real.log (U / (2 * Real.pi)) - 1) ^ 2 + 1) := by
  calc
    _ = ∫ t in 0..U, (Real.log t - Real.log (2 * Real.pi)) ^ 2 /
        (2 * Real.pi) ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le hU.le
      intro t ht
      simp only [mainDensity,
        Real.log_div ht.1.ne' (by positivity : 2 * Real.pi ≠ 0), div_pow]
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_logSquare _ hU,
        Real.log_div hU.ne' (by positivity : 2 * Real.pi ≠ 0)]
      ring

def smoothAmplitude (t : ℝ) : ℂ := a t * (mainDensity t : ℂ)

theorem measurable_smoothAmplitude : Measurable smoothAmplitude := by
  have ha : Measurable a := (continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_a t).continuousAt)).measurable
  have hm : Measurable mainDensity := by unfold mainDensity; fun_prop
  exact ha.mul (Complex.continuous_ofReal.measurable.comp hm)

theorem smoothAmplitude_weighted_sq (t : ℝ) :
    cayleyDenom t * ‖smoothAmplitude t‖ ^ 2 = mainDensity t ^ 2 := by
  simp only [smoothAmplitude, norm_mul, mul_pow, norm_a_sq, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  field_simp [(cayleyDenom_pos t).ne']

private theorem smoothAmplitude_integrable {U : ℝ} (hU : 0 < U) (n : ℕ) :
    IntegrableOn (fun t => smoothAmplitude t * q t ^ n) (Ioo 0 U) := by
  have hmd : MemLp mainDensity 2 (volume.restrict (Ioc 0 U)) := by
    apply (memLp_two_iff_integrable_sq (by
      have hm : Measurable mainDensity := by unfold mainDensity; fun_prop
      exact hm.aestronglyMeasurable)).mpr
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hU.le).mp
      (mainDensity_square_intervalIntegrable hU)
  have hi : IntervalIntegrable mainDensity volume 0 U := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hU.le]
    exact MemLp.integrable (by norm_num) hmd
  have hac : Continuous a := continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_a t).continuousAt)
  have hqc : Continuous q := continuous_const.sub hac
  have hh := hi.smul_continuousOn (hac.mul (hqc.pow n)).continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hU.le] at hh
  apply hh.congr_fun _ measurableSet_Ioo
  intro t _
  simp only [smoothAmplitude, Complex.real_smul, Pi.mul_apply, Pi.pow_apply]
  ring

theorem smoothHead_meanSquare_bound {U : ℝ} (hU : 0 < U) (N : ℕ) :
    meanSquare (smoothHead U) N ≤
      2 * U / (Real.pi * N) * ((Real.log (U / (2 * Real.pi)) - 1) ^ 2 + 1) := by
  by_cases hNzero : N = 0
  · subst N
    simp [meanSquare]
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNzero)
  let F : ℝ → ℂ := fun x => (2 : ℂ) * headAngleDensity smoothAmplitude U x
  have hw : IntegrableOn (fun t => cayleyDenom t * ‖smoothAmplitude t‖ ^ 2) (Ioo 0 U) := by
    simp_rw [smoothAmplitude_weighted_sq]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hU.le).mp
      (mainDensity_square_intervalIntegrable hU)
  have hF : MemLp F 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    convert (memLp_headAngleDensity hU measurable_smoothAmplitude hw).const_smul
      (2 : ℂ) using 1 <;> funext x <;> rfl
  have hcoef (n : ℕ) : (angleCoefficient F n).re = smoothHead U n := by
    rw [angleCoefficient_eq_integral]
    simp only [F, mul_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_headAngleDensity _ hU]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero,
      zero_mul, sub_zero]
    change 2 * RCLike.re (∫ t in Ioo 0 U, smoothAmplitude t * q t ^ n) =
      smoothHead U n
    rw [← integral_re (smoothAmplitude_integrable hU n), smoothHead,
      intervalIntegral.integral_of_le hU.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    change 2 * (smoothAmplitude t * q t ^ n).re = kernel n t * mainDensity t
    simp only [smoothAmplitude, kernel, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
    ring
  have henergy : (∫ x in -Real.pi..Real.pi, ‖F x‖ ^ 2) =
      4 * ∫ t in 0..U, mainDensity t ^ 2 := by
    have hp (x : ℝ) : ‖F x‖ ^ 2 = 4 * ‖headAngleDensity smoothAmplitude U x‖ ^ 2 := by
      norm_num [F, norm_mul, mul_pow]
    simp_rw [hp]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sq_headAngleDensity hU]
    simp_rw [smoothAmplitude_weighted_sq]
    rw [intervalIntegral.integral_of_le hU.le, integral_Ioc_eq_integral_Ioo]
  have hp := div_le_div_of_nonneg_right (angleCoefficient_real_sum_sq_le hF N)
    (Nat.cast_nonneg N)
  simp_rw [hcoef] at hp
  rw [henergy, integral_mainDensity_square hU] at hp
  change meanSquare (smoothHead U) N ≤ _ at hp
  convert hp using 1
  field_simp [Real.pi_ne_zero, hNpos.ne'] <;> ring

/-- The low smooth head also vanishes at the moving square-root height. -/
theorem tendsto_smoothHead_meanNorm_sqrt :
    Tendsto (fun N : ℕ => meanNorm (smoothHead (Real.sqrt (N : ℝ))) N) atTop (nhds 0) := by
  let c : ℝ := Real.log (2 * Real.pi) + 1
  let B : ℝ := 1 / 2 + 2 * c ^ 2 + 1
  let K : ℝ := 2 * B / Real.pi
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (show (0 : ℝ) < 1 by norm_num)
  have hbound : ∀ᶠ N : ℕ in atTop,
      meanSquare (smoothHead (Real.sqrt (N : ℝ))) N ≤ K * (N : ℝ) ^ (-1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      tendsto_natCast_atTop_atTop.eventually hsmall] with N hN hlog
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    have hU : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNp
    have hlog2 : Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa only [Real.rpow_two, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
        abs_of_nonneg (Real.rpow_nonneg hNp.le _)] using hlog
    have hlogid : Real.log (Real.sqrt (N : ℝ) / (2 * Real.pi)) - 1 =
        (1 / 2 : ℝ) * Real.log (N : ℝ) - c := by
      rw [Real.log_div hU.ne' (by positivity : 2 * Real.pi ≠ 0),
        Real.sqrt_eq_rpow, Real.log_rpow hNp]
      dsimp [c]
      ring
    have hpoly : (Real.log (Real.sqrt (N : ℝ) / (2 * Real.pi)) - 1) ^ 2 + 1 ≤
        B * (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hlogid]
      have hpow := Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hs := sq_nonneg ((1 / 2 : ℝ) * Real.log (N : ℝ) + c)
      have hc := mul_nonneg (show 0 ≤ 2 * c ^ 2 + 1 by positivity)
        (sub_nonneg.mpr hpow)
      dsimp [B]
      nlinarith only [hlog2, hs, hc]
    have hp : Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) =
        (N : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNp, ← Real.rpow_sub_one hNp.ne']
      norm_num
    calc
      meanSquare (smoothHead (Real.sqrt (N : ℝ))) N ≤
          2 * Real.sqrt (N : ℝ) / (Real.pi * N) *
            ((Real.log (Real.sqrt (N : ℝ) / (2 * Real.pi)) - 1) ^ 2 + 1) :=
        smoothHead_meanSquare_bound hU N
      _ ≤ 2 * Real.sqrt (N : ℝ) / (Real.pi * N) * (B * (N : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (2 * B / Real.pi) *
          (Real.sqrt (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by
        field_simp [Real.pi_ne_zero, hNp.ne'] <;> ring
      _ = K * (N : ℝ) ^ (-1 / 4 : ℝ) := by rw [hp]
  have hmajor : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-1 / 4 : ℝ)) atTop (nhds 0) := by
    simpa only [neg_div, one_div, Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul K
  have hsq : Tendsto (fun N : ℕ => meanSquare (smoothHead (Real.sqrt (N : ℝ))) N)
      atTop (nhds 0) := by
    apply squeeze_zero' _ hbound hmajor
    exact Filter.Eventually.of_forall (fun N => by rw [← meanNorm_sq]; positivity)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simp only [Function.comp_def, Real.sqrt_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun N => by
    change Real.sqrt (meanSquare (smoothHead (Real.sqrt (N : ℝ))) N) =
      meanNorm (smoothHead (Real.sqrt (N : ℝ))) N
    rw [← meanNorm_sq, Real.sqrt_sq (meanNorm_nonneg _ _)])

end D5.S3.Weil.ZeroData.CenteredLi
