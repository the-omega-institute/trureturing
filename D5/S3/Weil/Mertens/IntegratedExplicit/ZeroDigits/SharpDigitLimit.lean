/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/SharpDigitLimit
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/SharpDigitLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer the smoothed digit moment to the half-open sharp count. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.DigitTransfer

open Filter MeasureTheory Set Topology
open private integral_weight_complete_decades from D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments

noncomputable section

namespace Hyman40234

def strictZeroDigitCount (d k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, positiveOrdinateMeasure.real
    (Ico ((d : ℝ) * (10 : ℝ)^j) ((d + 1 : ℝ) * (10 : ℝ)^j))

private theorem compact_of_gap {κ : ℝ → ℝ}
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) : HasCompactSupport κ :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (hs.trans Ioo_subset_Icc_self)

private theorem log_decade_bound (k : ℕ) :
    Real.log (2 + (10 : ℝ)^k) ≤ ((k : ℝ) + 1) * Real.log 10 := by
  have hT : 1 ≤ (10 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hle : 2 + (10 : ℝ)^k ≤ 10 * (10 : ℝ)^k := by linarith
  have h := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  linarith

private theorem decade_integral_eq {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hK : HasCompactSupport κ) (hκ0 : κ 0 = 1)
    {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) (k : ℕ) :
    (∫ y in Ico (1 : ℝ) ((10 : ℝ)^k), (Hyman.weight d y - 1 / 9) * formulaDensity κ y) =
      (∑ j ∈ Finset.range k, ∫ y in Ico ((d : ℝ) * (10 : ℝ)^j)
        ((d + 1 : ℝ) * (10 : ℝ)^j), formulaDensity κ y) -
        (∫ y in Ico (1 : ℝ) ((10 : ℝ)^k), formulaDensity κ y) / 9 := by
  let T := (10 : ℝ)^k
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hi := formulaDensity_integrableOn_Ico hκ hK hκ0 1 T
  have hI : IntervalIntegrable (formulaDensity κ) volume 1 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (hi.congr_set_ae Ico_ae_eq_Ioc.symm)
  have hi' := hi.bdd_mul (Hyman.weight_measurable d).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Hyman.weight_nonneg _ _)]
      exact Hyman.weight_le_one _ _)
  have hdiv := hi.const_mul (1 / 9)
  simp only [sub_mul]
  rw [integral_sub hi' hdiv, integral_const_mul, integral_Ico_eq_integral_Ioc (f := fun y =>
    Hyman.weight d y * formulaDensity κ y), ← intervalIntegral.integral_of_le hT,
    integral_weight_complete_decades hd hd' k hI]
  have he (j : ℕ) :
      (∫ y in ((d : ℝ) * (10 : ℝ)^j)..((d + 1 : ℝ) * (10 : ℝ)^j), formulaDensity κ y) =
        ∫ y in Ico ((d : ℝ) * (10 : ℝ)^j) ((d + 1 : ℝ) * (10 : ℝ)^j), formulaDensity κ y := by
    rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), integral_Ico_eq_integral_Ioc]
  simp_rw [he]
  ring

theorem strict_zero_centered_limit {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ 2 κ) (he : Function.Even κ)
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) (hκ0 : κ 0 = 1)
    (h₀ : ∀ s, 0 ≤ frequencyKernel κ s)
    (hmom : Integrable (fun s => frequencyKernel κ s * (1 + |s|) ^ 2))
    (hmass : (∫ s, frequencyKernel κ s) = 1)
    {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    Tendsto (fun k : ℕ => (strictZeroDigitCount d k -
      positiveOrdinateMeasure.real (Ico 1 ((10 : ℝ)^k)) / 9) / (10 : ℝ)^k)
      atTop (𝓝 (Hyman.centeredLogCoefficient d / (2 * Real.pi))) := by
  have hκ₁ : ContDiff ℝ 1 κ := hκ.of_le (by norm_num)
  have hK := compact_of_gap hs
  let Z : ℕ → ℝ := fun k => strictZeroDigitCount d k -
    positiveOrdinateMeasure.real (Ico 1 ((10 : ℝ)^k)) / 9
  let S : ℕ → ℝ := fun k => ∫ y in Ico (1 : ℝ) ((10 : ℝ)^k),
    (Hyman.weight d y - 1 / 9) * formulaDensity κ y
  obtain ⟨C, hC, hw⟩ := sharp_positive_window_of_integrated_explicit_formula
  let B : ℝ := 2 * C * (∫ s, frequencyKernel κ s * (1 + |s|) ^ 2)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by norm_num) hC)
      (integral_nonneg fun s => mul_nonneg (h₀ s) (sq_nonneg _))
  have hwin {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) :
      ‖(∫ y in Ico a b, formulaDensity κ y) - positiveOrdinateMeasure.real (Ico a b)‖ ≤
        B * Real.log (2 + T) := hw ha hab hb hκ he hs h₀ hmom hmass
  have herr (k : ℕ) : ‖S k - Z k‖ ≤ B * Real.log 10 * ((k : ℝ) + 1) ^ 2 := by
    let T := (10 : ℝ)^k
    have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
    have hevery (j : ℕ) (hj : j ∈ Finset.range k) :
        ‖(∫ y in Ico ((d : ℝ) * (10 : ℝ)^j) ((d + 1 : ℝ) * (10 : ℝ)^j), formulaDensity κ y)
          - positiveOrdinateMeasure.real
            (Ico ((d : ℝ) * (10 : ℝ)^j) ((d + 1 : ℝ) * (10 : ℝ)^j))‖ ≤
          B * Real.log (2 + T) := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hdup : (d : ℝ) + 1 ≤ 10 := by exact_mod_cast (show d + 1 ≤ 10 by omega)
      have hj' := Finset.mem_range.1 hj
      apply hwin (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      calc
        _ ≤ 10 * (10 : ℝ)^j := by gcongr
        _ = (10 : ℝ)^(j + 1) := by rw [pow_succ']
        _ ≤ T := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum := (norm_sum_le (Finset.range k) _).trans (Finset.sum_le_sum hevery)
    rw [Finset.sum_sub_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hall := hwin (T := T) (a := 1) (b := T) (by norm_num) hT le_rfl
    dsimp only [S, Z]
    rw [decade_integral_eq hκ₁ hK hκ0 hd hd' k, strictZeroDigitCount]
    convert_to ‖((∑ j ∈ Finset.range k, ∫ y in Ico ((d : ℝ) * (10 : ℝ)^j)
        ((d + 1 : ℝ) * (10 : ℝ)^j), formulaDensity κ y) - strictZeroDigitCount d k) -
      ((∫ y in Ico (1 : ℝ) T, formulaDensity κ y) -
        positiveOrdinateMeasure.real (Ico 1 T)) / 9‖ ≤ _
    · congr 1
      unfold strictZeroDigitCount
      ring
    have htri := norm_sub_le
      ((∑ j ∈ Finset.range k, ∫ y in Ico ((d : ℝ) * (10 : ℝ)^j)
        ((d + 1 : ℝ) * (10 : ℝ)^j), formulaDensity κ y) - strictZeroDigitCount d k)
      (((∫ y in Ico (1 : ℝ) T, formulaDensity κ y) -
        positiveOrdinateMeasure.real (Ico 1 T)) / 9)
    refine htri.trans ?_
    rw [norm_div, Real.norm_of_nonneg (by norm_num : 0 ≤ (9 : ℝ))]
    have hlog := mul_le_mul_of_nonneg_left (log_decade_bound k) hB
    have hKL : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hlog0 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    unfold strictZeroDigitCount
    nlinarith only [hsum, hall, hlog, mul_le_mul_of_nonneg_left hlog hKL,
      mul_nonneg hB hlog0, mul_nonneg (mul_nonneg hB hlog0) hKL]
  have hsmall : Tendsto (fun k : ℕ => (S k - Z k) / (10 : ℝ)^k) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun k : ℕ => ((k : ℝ) + 1)^2 / (10 : ℝ)^k) atTop (𝓝 0) := by
      have h₂ := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 10)
      have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 10)
      have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 10)
      have h := (h₂.add (h₁.const_mul 2)).add h₀
      simp only [zero_add, mul_zero] at h
      refine h.congr fun k => ?_
      ring
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero
      (g := fun k : ℕ => (B * Real.log 10) * (((k : ℝ) + 1)^2 / (10 : ℝ)^k))
      (fun _ => norm_nonneg _) (fun k => ?_) ?_
    · rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (10 : ℝ)^k)]
      convert div_le_div_of_nonneg_right (herr k) (by positivity : 0 ≤ (10 : ℝ)^k) using 1
      ring
    · simpa using hpoly.const_mul (B * Real.log 10)
  have hS := centered_digit_formulaDensity_limit hκ₁ hK hκ0 hd hd'
  have h := hS.sub hsmall
  rw [sub_zero] at h
  refine h.congr fun k => ?_
  change S k / (10 : ℝ)^k - (S k - Z k) / (10 : ℝ)^k = _
  ring

end Hyman40234
