/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/EndpointTransfer
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/EndpointTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed endpoint bounds for averaged shifts of half-open intervals. -/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic

open MeasureTheory Set

noncomputable section

private def mask (a b : ℝ) : ℝ → ℝ := (Ico a b).indicator 1

private def box (a r : ℝ) : ℝ → ℝ := (Icc (a - r) (a + r)).indicator 1

/-- Translating a half-open interval can only change membership within the
closed endpoint neighborhoods, including atoms exactly at an endpoint. -/
private lemma mask_shift_le (a b s x : ℝ) :
    |mask (a + s) (b + s) x - mask a b x| ≤
      box a |s| x + box b |s| x := by
  have ha := neg_abs_le s
  have hb := le_abs_self s
  have hn (s : Set ℝ) : 0 ≤ s.indicator (1 : ℝ → ℝ) x :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  unfold mask box
  by_cases h₁ : x ∈ Ico (a + s) (b + s) <;> by_cases h₂ : x ∈ Ico a b
  · simp only [h₁, h₂, indicator_of_mem, Pi.one_apply, sub_self, abs_zero]
    exact add_nonneg (hn _) (hn _)
  · have h : x ∈ Icc (a - |s|) (a + |s|) ∨ x ∈ Icc (b - |s|) (b + |s|) := by
      simp only [mem_Ico, not_and_or, not_le, not_lt] at h₁ h₂
      rcases h₂ with hh | hh
      · exact Or.inl ⟨by linarith [h₁.1], by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith [h₁.2]⟩
    rcases h with h | h
    · simpa [h₁, h₂, h] using hn (Icc (b - |s|) (b + |s|))
    · simpa [h₁, h₂, h] using (show 0 ≤ (Icc (a - |s|) (a + |s|)).indicator
          (1 : ℝ → ℝ) x from indicator_nonneg (fun _ _ => zero_le_one) _)
  · have h : x ∈ Icc (a - |s|) (a + |s|) ∨ x ∈ Icc (b - |s|) (b + |s|) := by
      simp only [mem_Ico, not_and_or, not_le, not_lt] at h₁ h₂
      rcases h₁ with hh | hh
      · exact Or.inl ⟨by linarith [h₂.1], by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith [h₂.2]⟩
    rcases h with h | h
    · simpa [h₁, h₂, h] using hn (Icc (b - |s|) (b + |s|))
    · simpa [h₁, h₂, h] using (show 0 ≤ (Icc (a - |s|) (a + |s|)).indicator
          (1 : ℝ → ℝ) x from indicator_nonneg (fun _ _ => zero_le_one) _)
  · simpa [h₁, h₂] using add_nonneg (hn (Icc (a - |s|) (a + |s|)))
      (hn (Icc (b - |s|) (b + |s|)))

private lemma integrable_mask (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (a b : ℝ) :
    Integrable (mask a b) μ :=
  (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const measure_Ico_lt_top.ne)

private lemma integrable_box (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (a r : ℝ) :
    Integrable (box a r) μ :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)

private lemma shift_mass_le (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (a b s : ℝ) :
    |μ.real (Ico (a + s) (b + s)) - μ.real (Ico a b)| ≤
      μ.real (Icc (a - |s|) (a + |s|)) + μ.real (Icc (b - |s|) (b + |s|)) := by
  have hi := integrable_mask μ (a + s) (b + s)
  have hj := integrable_mask μ a b
  have hk := integrable_box μ a |s|
  have hl := integrable_box μ b |s|
  calc
    _ = |∫ x, mask (a + s) (b + s) x - mask a b x ∂μ| := by
      rw [integral_sub hi hj]
      simp [mask, integral_indicator_one measurableSet_Ico]
    _ ≤ ∫ x, |mask (a + s) (b + s) x - mask a b x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, box a |s| x + box b |s| x ∂μ :=
      integral_mono (hi.sub hj).abs (hk.add hl) (mask_shift_le a b s)
    _ = _ := by
      rw [integral_add hk hl]
      simp [box, integral_indicator_one measurableSet_Icc]

private lemma log_shift_le {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) :
    Real.log (2 + T + r) ≤ (1 + r) * Real.log (2 + T) := by
  have hp : 0 < 2 + T := by linarith
  have hinv : (2 + T)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact (inv_le_inv₀ hp (by norm_num : (0 : ℝ) < 2)).2 (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  have hbase : (2 + T)⁻¹ ≤ Real.log (2 + T) := by linarith
  have harg : 0 < (2 + T + r) / (2 + T) := div_pos (by linarith) hp
  have hlog' := Real.log_le_sub_one_of_pos harg
  rw [Real.log_div (by linarith : 2 + T + r ≠ 0) hp.ne'] at hlog'
  have heq : (2 + T + r) / (2 + T) - 1 = r * (2 + T)⁻¹ := by
    rw [add_div, div_self hp.ne', div_eq_mul_inv]
    ring
  rw [heq] at hlog'
  nlinarith [mul_le_mul_of_nonneg_left hbase hr]

/-- A measure with logarithmic endpoint mass and a nonnegative kernel with
finite second absolute moment has at most logarithmic averaged translation
error per interval. The two endpoints contribute separately. -/
theorem averaged_shift_mass_le (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {T a b C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hlocal : ∀ x ∈ ({a, b} : Set ℝ), ∀ r ≥ 0,
      μ.real (Icc (x - r) (x + r)) ≤ C * (1 + r) * Real.log (2 + T + r))
    {h : ℝ → ℝ} (hh : Measurable h) (h₀ : ∀ s, 0 ≤ h s)
    (hmom : Integrable (fun s => h s * (1 + |s|) ^ 2)) :
    |∫ s, h s * (μ.real (Ico (a + s) (b + s)) - μ.real (Ico a b))| ≤
      (2 * C * (∫ s, h s * (1 + |s|) ^ 2)) * Real.log (2 + T) := by
  let f : ℝ → ℝ := fun s => h s * (μ.real (Ico (a + s) (b + s)) - μ.real (Ico a b))
  have hmeas : Measurable (fun s => μ.real (Ico (a + s) (b + s))) := by
    let p : Set (ℝ × ℝ) := {z | a + z.1 ≤ z.2} ∩ {z | z.2 < b + z.1}
    have hm : MeasurableSet p := (measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
    have hi : StronglyMeasurable (p.indicator (1 : ℝ × ℝ → ℝ)) :=
      (measurable_const.indicator hm).stronglyMeasurable
    convert (hi.integral_prod_right' (ν := μ)).measurable using 1
    funext s
    have hfun : (fun x => p.indicator (1 : ℝ × ℝ → ℝ) (s, x)) =
        (Ico (a + s) (b + s)).indicator 1 := by
      funext x
      by_cases hx : x ∈ Ico (a + s) (b + s) <;>
        simp [p, hx, show (s, x) ∈ p ↔ x ∈ Ico (a + s) (b + s) from Iff.rfl]
    rw [hfun, integral_indicator_one measurableSet_Ico]
  have hmajor := hmom.const_mul (2 * C * Real.log (2 + T))
  have hbound (s : ℝ) : |f s| ≤ (2 * C * Real.log (2 + T)) * (h s * (1 + |s|) ^ 2) := by
    have ha := hlocal a (by simp) |s| (abs_nonneg s)
    have hb := hlocal b (by simp) |s| (abs_nonneg s)
    have hlog := log_shift_le hT (abs_nonneg s)
    have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ C * (1 + |s|) by positivity)
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (h₀ s)]
    calc
      _ ≤ h s * (μ.real (Icc (a - |s|) (a + |s|)) + μ.real (Icc (b - |s|) (b + |s|))) :=
        mul_le_mul_of_nonneg_left (shift_mass_le μ a b s) (h₀ s)
      _ ≤ h s * (2 * (C * (1 + |s|) * ((1 + |s|) * Real.log (2 + T)))) :=
        mul_le_mul_of_nonneg_left (by linarith [ha, hb, hs]) (h₀ s)
      _ = _ := by ring
  have hf : Integrable f := hmajor.mono'
    (hh.mul (hmeas.sub measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs] using hbound s)
  calc
    _ ≤ ∫ s, |f s| := abs_integral_le_integral_abs
    _ ≤ ∫ s, (2 * C * Real.log (2 + T)) * (h s * (1 + |s|) ^ 2) :=
      integral_mono hf.abs hmajor hbound
    _ = _ := by rw [integral_const_mul]; ring
