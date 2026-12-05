/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer from the centered explicit formula to sharp positive windows. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.ActualZeroOccurrenceCount

open MeasureTheory Set
open private cosineTransformFixed from D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.CenteredCosine
open D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest (archimedeanKernel)
open private shift_mass_le log_shift_le from D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.EndpointTransfer

set_option autoImplicit false

noncomputable section

namespace Hyman40234

private theorem kernel_integrable {h : ℝ → ℝ} (hh : Measurable h) (h₀ : ∀ s, 0 ≤ h s)
    (hmom : Integrable (fun s => h s * (1 + |s|) ^ 2)) : Integrable h := by
  refine hmom.mono' hh.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h₀ s)]
  exact le_mul_of_one_le_right (h₀ s) (one_le_pow₀ (by linarith [abs_nonneg s]))

/-- A window-integrated smoothing is the average of the translated sharp masses. -/
private theorem integral_window_eq_averaged_mass (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {T a b C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hlocal : ∀ x ∈ ({a, b} : Set ℝ), ∀ r ≥ 0,
      μ.real (Icc (x - r) (x + r)) ≤ C * (1 + r) * Real.log (2 + T + r))
    {h : ℝ → ℝ} (hh : Measurable h) (h₀ : ∀ s, 0 ≤ h s)
    (hmom : Integrable (fun s => h s * (1 + |s|) ^ 2)) :
    Integrable (fun s => h s * μ.real (Ico (a + s) (b + s))) ∧
      (∫ y in Ico a b, ∫ t, h (t - y) ∂μ) =
        ∫ s, h s * μ.real (Ico (a + s) (b + s)) := by
  let p : Set (ℝ × ℝ) := {z | a + z.1 ≤ z.2} ∩ {z | z.2 < b + z.1}
  have hp : MeasurableSet p := (measurableSet_le (by fun_prop) measurable_snd).inter
    (measurableSet_lt measurable_snd (by fun_prop))
  let F : ℝ × ℝ → ℝ := p.indicator (fun z => h z.1)
  have hFm : Measurable F := (hh.comp measurable_fst).indicator hp
  have hF (s : ℝ) : (fun t => F (s, t)) = (Ico (a + s) (b + s)).indicator (fun _ => h s) := by
    funext t
    by_cases ht : t ∈ Ico (a + s) (b + s) <;>
      simp [F, ht, show (s, t) ∈ p ↔ t ∈ Ico (a + s) (b + s) from Iff.rfl]
  have hF₀ (z : ℝ × ℝ) : 0 ≤ F z := indicator_nonneg (fun _ _ => h₀ _) _
  have hm : Measurable (fun s => μ.real (Ico (a + s) (b + s))) :=
    (measurable_measure_prodMk_left (ν := μ) hp).ennreal_toReal
  have hbound (s : ℝ) : μ.real (Ico (a + s) (b + s)) ≤
      (μ.real (Ico a b) + 2 * C * Real.log (2 + T)) * (1 + |s|) ^ 2 := by
    have hshift := le_abs_self (μ.real (Ico (a + s) (b + s)) - μ.real (Ico a b))
    have hlocal' := shift_mass_le μ a b s
    have ha := hlocal a (by simp) |s| (abs_nonneg s)
    have hb := hlocal b (by simp) |s| (abs_nonneg s)
    have hlog := mul_le_mul_of_nonneg_left (log_shift_le hT (abs_nonneg s))
      (show 0 ≤ C * (1 + |s|) by positivity)
    have hbase := le_mul_of_one_le_right (measureReal_nonneg (μ := μ) (s := Ico a b))
      (one_le_pow₀ (n := 2) (by linarith [abs_nonneg s] : 1 ≤ 1 + |s|))
    nlinarith only [hshift, hlocal', ha, hb, hlog, hbase]
  have hint : Integrable (fun s => h s * μ.real (Ico (a + s) (b + s))) := by
    refine (hmom.const_mul (μ.real (Ico a b) + 2 * C * Real.log (2 + T))).mono'
      (hh.mul hm).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h₀ s) measureReal_nonneg)]
    calc
      _ ≤ h s * ((μ.real (Ico a b) + 2 * C * Real.log (2 + T)) * (1 + |s|) ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound s) (h₀ s)
      _ = _ := by ring
  have hFint : Integrable F (volume.prod μ) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨ae_of_all _ fun s => ?_, ?_⟩
    · rw [hF]
      exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const measure_Ico_lt_top.ne)
    · convert hint using 1
      funext s
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ _), hF]
      rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]
  let G : ℝ × ℝ → ℝ := (Prod.fst ⁻¹' Ico a b).indicator (fun z => h (z.2 - z.1))
  have hGm : Measurable G :=
    (hh.comp (measurable_snd.sub measurable_fst)).indicator (measurable_fst measurableSet_Ico)
  have hG (t : ℝ) : (fun y => G (y, t)) = fun y => F (t - y, t) := by
    funext y
    have he : (t - y, t) ∈ p ↔ y ∈ Ico a b := by
      change (a + (t - y) ≤ t ∧ t < b + (t - y)) ↔ (a ≤ y ∧ y < b)
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hy : y ∈ Ico a b <;> simp [G, F, he, hy]
  have hpres (t : ℝ) : MeasurePreserving (fun y : ℝ => t - y) volume volume :=
    volume.measurePreserving_sub_left t
  have hGint : Integrable G (volume.prod μ) := by
    obtain ⟨hFi, hFn⟩ := (integrable_prod_iff' hFm.aestronglyMeasurable).1 hFint
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hFi] with t ht
      rw [hG]
      exact (hpres t).integrable_comp_of_integrable ht
    · convert hFn using 1
      funext t
      have hnorm : (fun y => ‖G (y, t)‖) = fun y => ‖F (t - y, t)‖ :=
        congrArg (fun f : ℝ → ℝ => fun y => ‖f y‖) (hG t)
      rw [hnorm]
      exact (hpres t).integral_comp (measurableEmbedding_subLeft t) (fun s => ‖F (s, t)‖)
  refine ⟨hint, ?_⟩
  calc
    _ = ∫ y, ∫ t, G (y, t) ∂μ := by
      rw [← integral_indicator measurableSet_Ico]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by by_cases hy : y ∈ Ico a b <;> simp [G, hy]
    _ = ∫ t, (∫ y, G (y, t)) ∂μ := by
      exact integral_integral_swap (f := fun y t => G (y, t)) hGint
    _ = ∫ t, (∫ s, F (s, t)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        dsimp only
        rw [hG]
        exact (hpres t).integral_comp (measurableEmbedding_subLeft t) (fun s => F (s, t))
    _ = ∫ s, ∫ t, F (s, t) ∂μ := by
      exact (integral_integral_swap (f := fun s t => F (s, t)) hFint).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun s => by
        dsimp only
        rw [hF, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

/-- The sharp positive count is within the endpoint-transfer bound of its signed smoothing. -/
theorem signed_smoothing_sharp_positive_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T a b : ℝ}, 0 < a → a ≤ b → b ≤ T →
      ∀ {h : ℝ → ℝ}, Measurable h → (∀ s, 0 ≤ h s) →
        Integrable (fun s => h s * (1 + |s|) ^ 2) → (∫ s, h s) = 1 →
      |(∫ y in Ico a b, ∫ t, h (t - y) ∂ordinateMeasure) -
          positiveOrdinateMeasure.real (Ico a b)| ≤
        (2 * C * (∫ s, h s * (1 + |s|) ^ 2)) * Real.log (2 + T) := by
  obtain ⟨C, hC, hcount⟩ := ordinateMeasure_closed_bound
  refine ⟨C, hC, ?_⟩
  intro T a b ha hab hb h hh h₀ hmom hmass
  have hT : 0 ≤ T := ha.le.trans (hab.trans hb)
  have hlocal : ∀ x ∈ ({a, b} : Set ℝ), ∀ r ≥ 0,
      ordinateMeasure.real (Icc (x - r) (x + r)) ≤ C * (1 + r) * Real.log (2 + T + r) := by
    intro x hx r hr
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with he | he
    · rw [he]
      exact hcount T a r ha.le (hab.trans hb) hr
    · rw [he]
      exact hcount T b r (ha.le.trans hab) hb hr
  obtain ⟨hint, hwindow⟩ := integral_window_eq_averaged_mass ordinateMeasure hT hC hlocal hh h₀ hmom
  have he : (∫ s, h s * (ordinateMeasure.real (Ico (a + s) (b + s)) -
      ordinateMeasure.real (Ico a b))) =
      (∫ s, h s * ordinateMeasure.real (Ico (a + s) (b + s))) -
        ordinateMeasure.real (Ico a b) := by
    simp_rw [mul_sub]
    rw [integral_sub hint ((kernel_integrable hh h₀ hmom).mul_const _),
      integral_mul_const, hmass, one_mul]
  rw [hwindow, ← ordinateMeasure_Ico_eq_positive ha, ← he]
  exact averaged_shift_mass_le ordinateMeasure hT hC hlocal hh h₀ hmom

/-- The sharp positive count compared with the centered pole and Archimedean
expression in the integrated explicit formula. -/
theorem sharp_positive_window_of_integrated_explicit_formula :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T a b : ℝ}, 0 < a → a ≤ b → b ≤ T →
      ∀ {κ : ℝ → ℝ}, ContDiff ℝ 2 κ → Function.Even κ →
        tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2) →
        (∀ s, 0 ≤ frequencyKernel κ s) →
        Integrable (fun s => frequencyKernel κ s * (1 + |s|) ^ 2) →
        (∫ s, frequencyKernel κ s) = 1 →
      |(∫ y in Ico a b,
          (∫ t, frequencyKernel κ (0 - t) ∂ordinateMeasure) +
            (∫ u in Ioi (0 : ℝ), (Real.exp (u / 2) - archimedeanKernel u) *
              (κ u * (Real.cos (y * u) - 1))) / Real.pi) -
          positiveOrdinateMeasure.real (Ico a b)| ≤
        (2 * C * (∫ s, frequencyKernel κ s * (1 + |s|) ^ 2)) * Real.log (2 + T) := by
  obtain ⟨C, hC, hwindow⟩ := signed_smoothing_sharp_positive_window
  refine ⟨C, hC, ?_⟩
  intro T a b ha hab hb κ hκ he hs h₀ hmom hmass
  have hmeas : Measurable (frequencyKernel κ) := by
    have hc : Continuous (fun p : ℝ × ℝ => Real.cos (p.1 * p.2) * κ p.2) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.cos (p.1 * p.2))).mul
        (hκ.continuous.comp continuous_snd)
    have hm : Measurable (cosineTransformFixed κ) :=
      (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    exact hm.div_const _
  have hsame (y : ℝ) :
      (∫ t, frequencyKernel κ (t - y) ∂ordinateMeasure) =
        (∫ t, frequencyKernel κ (0 - t) ∂ordinateMeasure) +
          (∫ u in Ioi (0 : ℝ), (Real.exp (u / 2) - archimedeanKernel u) *
            (κ u * (Real.cos (y * u) - 1))) / Real.pi := by
    have hflip : (∫ t, frequencyKernel κ (t - y) ∂ordinateMeasure) =
        ∫ t, frequencyKernel κ (y - t) ∂ordinateMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        change frequencyKernel κ (t - y) = frequencyKernel κ (y - t)
        rw [show t - y = -(y - t) by ring]
        simp only [frequencyKernel, cosineTransformFixed, neg_mul, Real.cos_neg]
    rw [hflip]
    linarith only [centered_ordinateMeasure_frequencyKernel hκ he hs y]
  have heq := setIntegral_congr_fun (μ := volume) (s := Ico a b) measurableSet_Ico
    (fun y _ => hsame y)
  rw [← heq]
  exact hwindow ha hab hb hmeas h₀ hmom hmass

end Hyman40234
