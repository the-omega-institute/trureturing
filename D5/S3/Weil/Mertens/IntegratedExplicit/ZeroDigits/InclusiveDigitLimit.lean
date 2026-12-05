/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/InclusiveDigitLimit
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/InclusiveDigitLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Add the inclusive upper atom and compute the normalized zero counts. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.SharpDigitLimit

open Filter MeasureTheory Set Topology
open private compact_of_gap log_decade_bound from D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.SharpDigitLimit
open private digit_in_decade from D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments

noncomputable section

namespace Hyman40234

def inclusiveZeroDigitCount (d k : ℕ) : ℝ :=
  strictZeroDigitCount d k + Hyman.weight d ((10 : ℝ)^k) *
    positiveOrdinateMeasure.real {((10 : ℝ)^k)}

private theorem strictZeroDigitCount_eq_measure {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9)
    (k : ℕ) : strictZeroDigitCount d k =
      positiveOrdinateMeasure.real (Hyman.digitSet d ∩ Ico 1 ((10 : ℝ)^k)) := by
  induction k with
  | zero => simp [strictZeroDigitCount]
  | succ k ih =>
    let T := (10 : ℝ)^k
    let U := (10 : ℝ)^(k + 1)
    have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
    have hU : T ≤ U := pow_le_pow_right₀ (by norm_num) (by omega)
    have hi := digit_in_decade hd hd' (k : ℤ)
    rw [zpow_natCast, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, Hyman.cell, zpow_natCast] at hi
    have hdis : Disjoint (Hyman.digitSet d ∩ Ico 1 T) (Hyman.digitSet d ∩ Ico T U) :=
      Ico_disjoint_Ico_same.mono inter_subset_right inter_subset_right
    have hb (a b : ℝ) : positiveOrdinateMeasure (Hyman.digitSet d ∩ Ico a b) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_right) measure_Ico_lt_top).ne
    change strictZeroDigitCount d (k + 1) = positiveOrdinateMeasure.real (Hyman.digitSet d ∩ Ico 1 U)
    rw [← Ico_union_Ico_eq_Ico hT hU, inter_union_distrib_left,
      measureReal_union hdis ((Hyman.digitSet_measurable d).inter measurableSet_Ico)
        (hb 1 T) (hb T U), ← ih]
    rw [show Hyman.digitSet d ∩ Ico T U = _ from hi]
    unfold strictZeroDigitCount
    rw [Finset.sum_range_succ]

theorem inclusiveZeroDigitCount_eq_measure {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) (k : ℕ) :
    inclusiveZeroDigitCount d k =
      positiveOrdinateMeasure.real (Hyman.digitSet d ∩ Icc 1 ((10 : ℝ)^k)) := by
  let T := (10 : ℝ)^k
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hs : Ico 1 T ∪ {T} = Icc 1 T := by
    simpa only [Icc_self] using Ico_union_Icc_eq_Icc hT (le_rfl : T ≤ T)
  have hdis : Disjoint (Hyman.digitSet d ∩ Ico 1 T) (Hyman.digitSet d ∩ {T}) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact ht.2.2.ne (Set.mem_singleton_iff.mp ht'.2)
  have hfinite : positiveOrdinateMeasure (Hyman.digitSet d ∩ Ico 1 T) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_Ico_lt_top).ne
  have hfinite' : positiveOrdinateMeasure (Hyman.digitSet d ∩ {T}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) (isCompact_singleton.measure_lt_top)).ne
  change strictZeroDigitCount d k + Hyman.weight d T * positiveOrdinateMeasure.real {T} = _
  rw [strictZeroDigitCount_eq_measure hd hd' k, ← hs, inter_union_distrib_left,
    measureReal_union hdis ((Hyman.digitSet_measurable d).inter (measurableSet_singleton T))
      hfinite hfinite']
  suffices Hyman.weight d T * positiveOrdinateMeasure.real {T} =
      positiveOrdinateMeasure.real (Hyman.digitSet d ∩ {T}) by rw [this]
  by_cases ht : T ∈ Hyman.digitSet d
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr ht)]
    simp [Hyman.weight, ht]
  · have he : Hyman.digitSet d ∩ {T} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro t ⟨h, ht'⟩
      rw [Set.mem_singleton_iff.mp ht'] at h
      exact ht h
    simp [Hyman.weight, ht, he]

private theorem positive_zero_atom_limit :
    Tendsto (fun k : ℕ => positiveOrdinateMeasure.real {((10 : ℝ)^k)} / (10 : ℝ)^k)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := positiveOrdinateMeasure_closed_bound
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 10)
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 10)
  have hvanish : Tendsto (fun k : ℕ => (C * Real.log 10) *
      (((k : ℝ) + 1) / (10 : ℝ)^k)) atTop (𝓝 0) := by
    have h := (h₁.add h₀).const_mul (C * Real.log 10)
    simp only [zero_add, mul_zero] at h
    refine h.congr fun k => ?_
    ring
  refine squeeze_zero (fun _ => div_nonneg measureReal_nonneg (by positivity)) (fun k => ?_) hvanish
  let T := (10 : ℝ)^k
  have hb := hbound T T 0 (by positivity) le_rfl le_rfl
  simp only [sub_zero, add_zero, Icc_self, mul_one] at hb
  change positiveOrdinateMeasure.real {T} / T ≤ _
  calc
    _ ≤ (C * Real.log (2 + T)) / T := div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ (C * (((k : ℝ) + 1) * Real.log 10)) / T :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_decade_bound k) hC) (by positivity)
    _ = _ := by ring

private theorem integral_density_total_limit {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hK : HasCompactSupport κ) (hκ0 : κ 0 = 1) :
    Tendsto (fun k : ℕ => (∫ y in Ico (1 : ℝ) ((10 : ℝ)^k), formulaDensity κ y) /
      ((k : ℝ) * (10 : ℝ)^k)) atTop (𝓝 (Real.log 10 / (2 * Real.pi))) := by
  obtain ⟨c, hc⟩ := formulaDensity_log_limit hκ hK hκ0
  let r : ℝ → ℝ := fun t => formulaDensity κ t - Real.log t / (2 * Real.pi) - c
  have hlog (T : ℝ) : IntegrableOn Real.log (Ico 1 T) :=
    (intervalIntegral.intervalIntegrable_log' (a := 1) (b := T)).1.congr_set_ae Ico_ae_eq_Ioc
  have hr (T : ℝ) : IntegrableOn r (Ico 1 T) :=
    ((formulaDensity_integrableOn_Ico hκ hK hκ0 1 T).sub ((hlog T).div_const _)).sub
      (integrableOn_const measure_Ico_lt_top.ne)
  have hp : Tendsto (fun k : ℕ => (10 : ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hav := (weighted_error_average (w := fun _ => 1) measurable_const
    (by simp) hr hc).comp hp
  have hV : Tendsto (fun k : ℕ => (1 : ℝ) - ((10 : ℝ)^k)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hp)
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((hav.add (hV.mul_const (c - (1 : ℝ) / (2 * Real.pi)))).mul hinv).const_add
    (Real.log 10 / (2 * Real.pi))
  simp only [one_mul, zero_add, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  let T := (10 : ℝ)^k
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT0 : T ≠ 0 := (lt_of_lt_of_le zero_lt_one hT).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hl : (∫ y in Ico (1 : ℝ) T, Real.log y) =
      T * ((k : ℝ) * Real.log 10) - (T - 1) := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
      integral_log, Real.log_one]
    dsimp only [T]
    rw [Real.log_pow]
    ring
  have hd (t : ℝ) : formulaDensity κ t = r t + Real.log t / (2 * Real.pi) + c := by
    dsimp [r]
    ring
  have hh : (∫ y in Ico (1 : ℝ) T, formulaDensity κ y) =
      (∫ y in Ico (1 : ℝ) T, r y) +
        (T * ((k : ℝ) * Real.log 10) - (T - 1)) / (2 * Real.pi) + (T - 1) * c := by
    let L : ℝ → ℝ := fun t => Real.log t / (2 * Real.pi)
    let C : ℝ → ℝ := fun _ => c
    have hL : IntegrableOn L (Ico 1 T) := (hlog T).div_const (2 * Real.pi)
    have hC : IntegrableOn C (Ico 1 T) := integrableOn_const measure_Ico_lt_top.ne
    calc
      _ = ∫ y in Ico (1 : ℝ) T, (r + L) y + C y :=
        setIntegral_congr_fun measurableSet_Ico (fun t _ => hd t)
      _ = _ := by
        rw [integral_add ((hr T).add hL) hC]
        change (∫ y in Ico (1 : ℝ) T, r y + L y) + _ = _
        rw [integral_add (hr T) hL]
        dsimp only [L, C]
        rw [integral_div, hl, setIntegral_const, Real.volume_real_Ico_of_le hT, smul_eq_mul]
  change Real.log 10 / (2 * Real.pi) +
      (((∫ y in Ico (1 : ℝ) T, r y) / T) +
        (1 - T⁻¹) * (c - 1 / (2 * Real.pi))) * (k : ℝ)⁻¹ =
    (∫ y in Ico (1 : ℝ) T, formulaDensity κ y) / ((k : ℝ) * T)
  rw [hh]
  field_simp
  <;> ring

/-- The centered inclusive numerator and total count at their respective scales. -/
theorem inclusive_zero_digit_normalizations {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ 2 κ) (he : Function.Even κ)
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) (hκ0 : κ 0 = 1)
    (h₀ : ∀ s, 0 ≤ frequencyKernel κ s)
    (hmom : Integrable (fun s => frequencyKernel κ s * (1 + |s|) ^ 2))
    (hmass : (∫ s, frequencyKernel κ s) = 1)
    {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    (Tendsto (fun k : ℕ => (inclusiveZeroDigitCount d k -
      (Zeta23.Ncount 0 ((10 : ℝ)^k) : ℝ) / 9) / (10 : ℝ)^k)
      atTop (𝓝 (Hyman.centeredLogCoefficient d / (2 * Real.pi)))) ∧
    (Tendsto (fun k : ℕ => (Zeta23.Ncount 0 ((10 : ℝ)^k) : ℝ) / ((k : ℝ) * (10 : ℝ)^k))
      atTop (𝓝 (Real.log 10 / (2 * Real.pi)))) := by
  let T : ℕ → ℝ := fun k => 10 ^ k
  let N : ℕ → ℝ := fun k => Zeta23.Ncount 0 (T k)
  let S : ℕ → ℝ := fun k => positiveOrdinateMeasure.real (Ico 1 (T k))
  let A : ℕ → ℝ := fun k => positiveOrdinateMeasure.real {T k}
  have hT (k : ℕ) : 1 ≤ T k := one_le_pow₀ (by norm_num)
  have hN (k : ℕ) : S k + A k = N k := positiveOrdinateMeasure_inclusive_cutoff (hT k)
  have hκ₁ : ContDiff ℝ 1 κ := hκ.of_le (by norm_num)
  have hK := compact_of_gap hs
  have ha : Tendsto (fun k => A k / T k) atTop (𝓝 0) := positive_zero_atom_limit
  have hcent : Tendsto (fun k => (inclusiveZeroDigitCount d k - N k / 9) / T k)
      atTop (𝓝 (Hyman.centeredLogCoefficient d / (2 * Real.pi))) := by
    have hE : Tendsto (fun k => (Hyman.weight d (T k) - 1 / 9) * (A k / T k))
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hnorm : Tendsto (fun k => ‖A k / T k‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using ha.norm
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hnorm
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Hyman.weight_nonneg d (T k)],
        by linarith [Hyman.weight_le_one d (T k)]⟩
    have h := (strict_zero_centered_limit hκ he hs hκ0 h₀ hmom hmass hd hd').add hE
    rw [add_zero] at h
    refine h.congr fun k => ?_
    change (strictZeroDigitCount d k - S k / 9) / T k +
      (Hyman.weight d (T k) - 1 / 9) * (A k / T k) = _
    rw [← hN k]
    unfold inclusiveZeroDigitCount
    change _ = (strictZeroDigitCount d k + Hyman.weight d (T k) * A k -
      (S k + A k) / 9) / T k
    ring
  have hden : Tendsto (fun k => N k / ((k : ℝ) * T k)) atTop
      (𝓝 (Real.log 10 / (2 * Real.pi))) := by
    obtain ⟨C, hC, hw⟩ := sharp_positive_window_of_integrated_explicit_formula
    let B : ℝ := 2 * C * (∫ s, frequencyKernel κ s * (1 + |s|) ^ 2)
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) hC)
      (integral_nonneg fun s => mul_nonneg (h₀ s) (sq_nonneg _))
    let E : ℕ → ℝ := fun k => (∫ y in Ico (1 : ℝ) (T k), formulaDensity κ y) - S k
    have hE (k : ℕ) : ‖E k‖ ≤ B * Real.log (2 + T k) :=
      hw (by norm_num) (hT k) le_rfl hκ he hs h₀ hmom hmass
    have hsE : Tendsto (fun k => E k / ((k : ℝ) * T k)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)
      have H := (tendsto_inv_atTop_zero.comp hp).const_mul (2 * B * Real.log 10)
      simp only [mul_zero] at H
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ H
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hkt : 0 < (k : ℝ) * T k := mul_pos (by linarith) ((by norm_num : (0 : ℝ) < 1).trans_le (hT k))
      have hlog := mul_le_mul_of_nonneg_left (log_decade_bound k) hB
      have hle : B * (((k : ℝ) + 1) * Real.log 10) ≤ (2 * B * Real.log 10) * k := by
        calc
          _ = (B * Real.log 10) * ((k : ℝ) + 1) := by ring
          _ ≤ (B * Real.log 10) * (2 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg hB (Real.log_nonneg (by norm_num)))
          _ = _ := by ring
      rw [norm_div, Real.norm_of_nonneg hkt.le, div_le_iff₀ hkt]
      change ‖E k‖ ≤ ((2 * B * Real.log 10) * (T k)⁻¹) * ((k : ℝ) * T k)
      have hTk : T k ≠ 0 := by linarith [hT k]
      calc
        _ ≤ _ := (hE k).trans (hlog.trans hle)
        _ = _ := by field_simp
    have hsa : Tendsto (fun k => A k / ((k : ℝ) * T k)) atTop (𝓝 0) := by
      have hi : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h := ha.mul hi
      rw [zero_mul] at h
      refine h.congr fun k => ?_
      change A k / T k * (k : ℝ)⁻¹ = _
      rw [← div_eq_mul_inv, div_div, mul_comm (T k) (k : ℝ)]
    have h := ((integral_density_total_limit hκ₁ hK hκ0).sub hsE).add hsa
    simp only [sub_zero, add_zero] at h
    refine h.congr fun k => ?_
    change (∫ y in Ico (1 : ℝ) (T k), formulaDensity κ y) / ((k : ℝ) * T k) -
      E k / ((k : ℝ) * T k) + A k / ((k : ℝ) * T k) = _
    rw [← hN k]
    dsimp only [E]
    ring
  exact ⟨hcent, hden⟩

theorem inclusive_zero_digit_limit {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ 2 κ) (he : Function.Even κ)
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) (hκ0 : κ 0 = 1)
    (h₀ : ∀ s, 0 ≤ frequencyKernel κ s)
    (hmom : Integrable (fun s => frequencyKernel κ s * (1 + |s|) ^ 2))
    (hmass : (∫ s, frequencyKernel κ s) = 1)
    {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    Tendsto (fun k : ℕ => (k : ℝ) *
      (inclusiveZeroDigitCount d k / (Zeta23.Ncount 0 ((10 : ℝ)^k) : ℝ) - 1 / 9))
      atTop (𝓝 (Hyman.centeredLogCoefficient d / Real.log 10)) := by
  let T : ℕ → ℝ := fun k => 10 ^ k
  let N : ℕ → ℝ := fun k => Zeta23.Ncount 0 (T k)
  have hT (k : ℕ) : 1 ≤ T k := one_le_pow₀ (by norm_num)
  obtain ⟨hcent, hden⟩ := inclusive_zero_digit_normalizations hκ he hs hκ0 h₀ hmom hmass hd hd'
  have hlog : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  have hden0 : Real.log 10 / (2 * Real.pi) ≠ 0 := div_ne_zero hlog (by positivity)
  have hev : ∀ᶠ k in atTop, 0 < N k / ((k : ℝ) * T k) :=
    hden.eventually (lt_mem_nhds (by positivity : 0 < Real.log 10 / (2 * Real.pi)))
  have h := hcent.div hden hden0
  have hcoeff : (Hyman.centeredLogCoefficient d / (2 * Real.pi)) / (Real.log 10 / (2 * Real.pi)) =
      Hyman.centeredLogCoefficient d / Real.log 10 := by field_simp
  rw [hcoeff] at h
  refine h.congr' ?_
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with k hk hk'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk'.ne'
  have hT0 : T k ≠ 0 := by linarith [hT k]
  have hN0 : N k ≠ 0 := by
    intro hz
    simp [hz] at hk
  change ((inclusiveZeroDigitCount d k - N k / 9) / T k) / (N k / ((k : ℝ) * T k)) =
    (k : ℝ) * (inclusiveZeroDigitCount d k / N k - 1 / 9)
  field_simp
  <;> ring

end Hyman40234
