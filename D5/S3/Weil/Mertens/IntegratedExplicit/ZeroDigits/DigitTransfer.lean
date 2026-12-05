/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DigitTransfer
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DigitTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Apply shared decimal moments to the Archimedean density. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.ArchimedeanLogDensity
import D5.S3.Analytic.Asymptotics.PrimeDigits.CompleteDecadeMoments

open Filter MeasureTheory Set Topology Real

noncomputable section

namespace Hyman40234

theorem weighted_error_average {w r : ℝ → ℝ} (hw : Measurable w)
    (hw₁ : ∀ t, ‖w t‖ ≤ 1)
    (hr : ∀ T : ℝ, IntegrableOn r (Ico 1 T))
    (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun T => (∫ t in Ico (1 : ℝ) T, w t * r t) / T) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : ∀ᶠ t : ℝ in atTop, ‖r t‖ < ε / 2 := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hlim (ε / 2) (by positivity)
  obtain ⟨S, hS⟩ := eventually_atTop.1 ht
  let R := max 1 S
  have hR : 1 ≤ R := le_max_left _ _
  let A := ∫ t in Ico (1 : ℝ) R, w t * r t
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (2 * ‖A‖ / ε),
    eventually_gt_atTop (0 : ℝ)] with T hRT hT hT0
  have hfirst : ‖A‖ / T < ε / 2 := by
    rw [div_lt_iff₀ hT0]
    have h := (div_lt_iff₀ hε).1 hT
    linarith
  have hsecond : ‖∫ t in Ico R T, w t * r t‖ ≤ (ε / 2) * (T - R) := by
    rw [← Real.volume_real_Ico_of_le hRT]
    apply norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top
    intro t ht
    rw [norm_mul]
    calc
      _ ≤ ‖r t‖ := mul_le_of_le_one_left (norm_nonneg _) (hw₁ t)
      _ ≤ ε / 2 := (hS t ((le_max_right _ _ : S ≤ R).trans ht.1)).le
  have hpart (a b : ℝ) (ha : 1 ≤ a) : IntegrableOn (fun t => w t * r t) (Ico a b) :=
    ((hr b).mono_set (fun _ hx => ⟨ha.trans hx.1, hx.2⟩)).bdd_mul
      hw.aestronglyMeasurable (ae_of_all _ hw₁)
  rw [dist_zero_right, norm_div, Real.norm_eq_abs T, abs_of_pos hT0,
    ← Ico_union_Ico_eq_Ico hR hRT,
    setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico (hpart _ _ le_rfl) (hpart _ _ hR)]
  change ‖A + _‖ / T < ε
  calc
    _ ≤ (‖A‖ + ‖∫ t in Ico R T, w t * r t‖) / T :=
      div_le_div_of_nonneg_right (norm_add_le _ _) hT0.le
    _ ≤ ‖A‖ / T + ε / 2 := by
      rw [add_div]
      apply add_le_add_right
      rw [div_le_iff₀ hT0]
      exact hsecond.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ < ε := by linarith

theorem formulaDensity_integrableOn_Ico {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hK : HasCompactSupport κ) (hκ0 : κ 0 = 1) (a b : ℝ) :
    IntegrableOn (formulaDensity κ) (Ico a b) := by
  have hh := regularPart_integrable hκ hK hκ0
  have hm : Measurable (regularPart κ) := by
    have := hκ.continuous
    unfold regularPart D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest.archimedeanKernel
    exact ((this.measurable.mul
      ((Real.measurable_exp.comp (measurable_id.div_const 2)).sub
        ((Real.measurable_exp.comp (measurable_id.neg.div_const 2)).div
          ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub
            measurable_const)))).add
        ((Real.measurable_exp.comp measurable_id.neg).div (measurable_const.mul measurable_id)))
  let F : ℝ → ℝ := fun y => ∫ u in Ioi (0 : ℝ), regularPart κ u * Real.cos (y * u)
  have hF : Measurable F := by
    have hp : Measurable (fun p : ℝ × ℝ => regularPart κ p.2 * Real.cos (p.1 * p.2)) :=
      (hm.comp measurable_snd).mul (by fun_prop)
    exact (hp.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
  have hFb (y : ℝ) : ‖F y‖ ≤ ∫ u in Ioi (0 : ℝ), ‖regularPart κ u‖ := by
    refine norm_integral_le_of_norm_le hh.norm (ae_of_all _ fun u => ?_)
    rw [norm_mul, Real.norm_eq_abs (Real.cos (y * u))]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hFi : IntegrableOn F (Ico a b) :=
    (integrableOn_const (C := ∫ u in Ioi (0 : ℝ), ‖regularPart κ u‖) measure_Ico_lt_top.ne)
      |>.mono' hF.aestronglyMeasurable (ae_of_all _ hFb)
  have hc : Continuous (fun y : ℝ => Real.log (1 + y ^ 2) / 4) :=
    ((continuous_const.add (continuous_id.pow 2)).log
      (fun y : ℝ => by change 1 + y ^ 2 ≠ 0; positivity)).div_const 4
  have hlog : IntegrableOn (fun y : ℝ => Real.log (1 + y ^ 2) / 4) (Ico a b) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hbase : IntegrableOn (fun _ : ℝ => ∫ t, frequencyKernel κ (0 - t) ∂ordinateMeasure)
      (Ico a b) := integrableOn_const measure_Ico_lt_top.ne
  have hreg : IntegrableOn (fun _ : ℝ => ∫ u in Ioi (0 : ℝ), regularPart κ u) (Ico a b) :=
    integrableOn_const measure_Ico_lt_top.ne
  refine (hbase.add (((hlog.sub hreg).add hFi).div_const Real.pi)).congr ?_
  exact ae_of_all _ fun y => by
    change _ = formulaDensity κ y
    rw [formulaDensity, centeredTerm_exact hh y]
    rfl

theorem centered_digit_formulaDensity_limit {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hK : HasCompactSupport κ) (hκ0 : κ 0 = 1)
    {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    Tendsto (fun k : ℕ => (∫ t in Ico (1 : ℝ) ((10 : ℝ)^k),
      (Hyman.weight d t - 1 / 9) * formulaDensity κ t) / (10 : ℝ)^k)
      atTop (𝓝 (Hyman.centeredLogCoefficient d / (2 * Real.pi))) := by
  obtain ⟨c, hc⟩ := formulaDensity_log_limit hκ hK hκ0
  let w : ℝ → ℝ := fun t => Hyman.weight d t - 1 / 9
  let r : ℝ → ℝ := fun t => formulaDensity κ t - Real.log t / (2 * Real.pi) - c
  have hw : Measurable w := (Hyman.weight_measurable d).sub_const _
  have hw₁ (t : ℝ) : ‖w t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp [w]; linarith [Hyman.weight_nonneg d t],
      by dsimp [w]; linarith [Hyman.weight_le_one d t]⟩
  have hlog (T : ℝ) : IntegrableOn Real.log (Ico 1 T) := by
    exact (intervalIntegral.intervalIntegrable_log' (a := 1) (b := T)).1.congr_set_ae Ico_ae_eq_Ioc
  have hr (T : ℝ) : IntegrableOn r (Ico 1 T) :=
    ((formulaDensity_integrableOn_Ico hκ hK hκ0 1 T).sub ((hlog T).div_const _)).sub
      (integrableOn_const measure_Ico_lt_top.ne)
  have hpow : Tendsto (fun k : ℕ => (10 : ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hav := (weighted_error_average hw hw₁ hr hc).comp hpow
  have hmain : Tendsto (fun k : ℕ => (1 - ((10 : ℝ)^k)⁻¹) *
      (Hyman.centeredLogCoefficient d / (2 * Real.pi))) atTop
      (𝓝 (Hyman.centeredLogCoefficient d / (2 * Real.pi))) := by
    have hi := tendsto_inv_atTop_zero.comp hpow
    simpa only [Function.comp_apply, sub_zero, one_mul] using
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hi).mul_const (Hyman.centeredLogCoefficient d / (2 * Real.pi))
  have hsum := hav.add hmain
  rw [zero_add] at hsum
  refine hsum.congr (fun k => ?_)
  let T := (10 : ℝ)^k
  have h0 : T ≠ 0 := by dsimp [T]; positivity
  have hm := Hyman.centered_complete_decade_log_moment hd hd' k
  change (∫ t in Ico (1 : ℝ) T, w t) = 0 ∧
    (∫ t in Ico (1 : ℝ) T, w t * Real.log t) = (T - 1) * Hyman.centeredLogCoefficient d at hm
  have hD (t : ℝ) : w t * formulaDensity κ t =
      (w t * r t + (w t * Real.log t) / (2 * Real.pi)) + w t * c := by
    dsimp only [r]
    ring
  have hwi : IntegrableOn w (Ico 1 T) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne).mono'
      hw.aestronglyMeasurable (ae_of_all _ hw₁)
  have hri := (hr T).bdd_mul hw.aestronglyMeasurable (ae_of_all _ hw₁)
  have hli := ((hlog T).bdd_mul hw.aestronglyMeasurable (ae_of_all _ hw₁)).div_const (2 * Real.pi)
  have he : (∫ t in Ico (1 : ℝ) T, w t * formulaDensity κ t) =
      (∫ t in Ico (1 : ℝ) T, w t * r t) +
        (T - 1) * Hyman.centeredLogCoefficient d / (2 * Real.pi) := by
    let F : ℝ → ℝ := fun t => w t * r t
    let L : ℝ → ℝ := fun t => (w t * Real.log t) / (2 * Real.pi)
    let C : ℝ → ℝ := fun t => w t * c
    have hF : IntegrableOn F (Ico 1 T) := hri
    have hL : IntegrableOn L (Ico 1 T) := hli
    have hC : IntegrableOn C (Ico 1 T) := hwi.mul_const c
    calc
      _ = ∫ t in Ico (1 : ℝ) T, (F + L) t + C t := by
        exact setIntegral_congr_fun measurableSet_Ico (fun t _ => hD t)
      _ = _ := by
        rw [integral_add (hF.add hL) hC]
        change (∫ t in Ico (1 : ℝ) T, F t + L t) + _ = _
        rw [integral_add hF hL]
        dsimp only [F, L, C]
        rw [integral_div, integral_mul_const, hm.1, hm.2, zero_mul, add_zero]
  change (∫ t in Ico (1 : ℝ) T, w t * r t) / T +
      (1 - T⁻¹) * (Hyman.centeredLogCoefficient d / (2 * Real.pi)) =
    (∫ t in Ico (1 : ℝ) T, w t * formulaDensity κ t) / T
  rw [he]
  field_simp
  <;> ring

end Hyman40234
