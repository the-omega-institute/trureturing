/- GID: D5/S3/Analytic/Fourier/CenteredEvenMoment
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CenteredEvenMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc]
   utility: none
   digest: The centered cosine quotient converges to its extended even moment. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The extended even-moment limit for a centered cosine difference. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace D5.S3.Analytic.Fourier.CenteredEvenMoment

private noncomputable def quotient (n : ℕ) (h x : ℝ) : ℝ :=
  (2 - 2 * Real.cos (h * x)) ^ n / h ^ (2 * n)

private theorem sinc_factor (n : ℕ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    quotient n h x = (x ^ 2 * Real.sinc (h * x / 2) ^ 2) ^ n := by
  have trig : 2 - 2 * Real.cos (h * x) = 4 * Real.sin (h * x / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (h * x / 2) = h * x by ring]
    ring
  unfold quotient
  rw [pow_mul, ← div_pow]
  congr 1
  by_cases hx : x = 0
  · simp [hx]
  · rw [trig, Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hh hx) (by norm_num))]
    field_simp
    ring

private theorem quotient_le (n : ℕ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    quotient n h x ≤ x ^ (2 * n) := by
  rw [sinc_factor n hh, pow_mul]
  apply pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hs : Real.sinc (h * x / 2) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by simpa using Real.abs_sinc_le_one (h * x / 2))
  simpa using mul_le_mul_of_nonneg_left hs (sq_nonneg x)

private theorem pointwise (n : ℕ) (x : ℝ) :
    Tendsto (fun h : ℝ => ENNReal.ofReal (quotient n h x)) (𝓝[≠] 0)
      (𝓝 (ENNReal.ofReal (x ^ (2 * n)))) := by
  let f (h : ℝ) := ENNReal.ofReal ((x ^ 2 * Real.sinc (h * x / 2) ^ 2) ^ n)
  have hcont : Continuous f := ENNReal.continuous_ofReal.comp
    ((continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop)).pow 2)).pow n)
  have hlim : Tendsto f (𝓝[≠] 0) (𝓝 (ENNReal.ofReal (x ^ (2 * n)))) := by
    simpa only [f, zero_mul, zero_div, Real.sinc_zero, one_pow, mul_one, pow_mul] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [sinc_factor n (by simpa only [mem_compl_iff, mem_singleton_iff] using hh)]

/-- Integration of the normalized centered cosine kernel tends to the extended even moment,
including when the moment is infinite. -/
theorem tendsto_centered_even_moment (μ : Measure ℝ) (n : ℕ) :
    Tendsto (fun h : ℝ => ∫⁻ x, ENNReal.ofReal
      ((2 - 2 * Real.cos (h * x)) ^ n / h ^ (2 * n)) ∂μ) (𝓝[≠] 0)
      (𝓝 (∫⁻ x, ENNReal.ofReal (x ^ (2 * n)) ∂μ)) := by
  change Tendsto (fun h : ℝ => ∫⁻ x, ENNReal.ofReal (quotient n h x) ∂μ) _ _
  apply tendsto_of_le_liminf_of_limsup_le
  · calc
      _ = ∫⁻ x, liminf (fun h : ℝ => ENNReal.ofReal (quotient n h x)) (𝓝[≠] 0) ∂μ :=
        lintegral_congr fun x => (pointwise n x).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le fun h => by
        unfold quotient
        fun_prop
  · refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall fun _ => bot_le)) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (quotient_le n
      (by simpa only [mem_compl_iff, mem_singleton_iff] using hh) x)
  · exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  · exact ⟨0, Eventually.of_forall fun _ => bot_le⟩

end D5.S3.Analytic.Fourier.CenteredEvenMoment
