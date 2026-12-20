/- GID: D5/S3/Geometry/ProbabilityTransport/SignedSurvivalUniform
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/SignedSurvivalUniform
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: An upper cutoff attains every feasible uniform tolerance for a separated signed residual. -/

import D5.S3.Geometry.ProbabilityTransport.OneSidedSurvivalCorrection

namespace CostTransport.SignedSurvivalUniform

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open CostTransport.ReciprocalMomentCorrection (correction)
open CostTransport.OneSidedSurvivalCorrection (exists_optimal_cutoff)
open D5.S3.Analytic.Interpolation.RelativeBandRecovery (survivalKernel_swing)

private theorem kernel_bounds {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    0 ≤ max (1 - t / w) 0 ∧ max (1 - t / w) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [div_nonneg ht hw.le]) zero_le_one⟩

private theorem weighted_kernel_integrable (μ : Measure ℝ) (h : ℝ → ℝ)
    (hi : Integrable h μ) (hpos : ∀ᵐ w ∂μ, 0 < w) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun w => h w * max (1 - t / w) 0) μ := by
  refine hi.mul_bdd (c := (1 : ℝ))
    ((measurable_const.sub (measurable_const.div measurable_id)).max
      measurable_const).aestronglyMeasurable ?_
  filter_upwards [hpos] with w hw
  rw [Real.norm_of_nonneg (kernel_bounds hw ht).1]
  exact (kernel_bounds hw ht).2

private theorem capped_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ → ℝ)
    (hm : Measurable h) (Δ : ℝ≥0) (hb : ∀ᵐ w ∂μ, 0 ≤ h w ∧ h w ≤ Δ) :
    Integrable h μ :=
  Integrable.of_bound hm.aestronglyMeasurable Δ
    (hb.mono fun _ hw => (Real.norm_of_nonneg hw.1).trans_le hw.2)

private theorem correction_le_at_cutoff (μ : Measure ℝ) (h : ℝ → ℝ)
    (hi : Integrable h μ) (hn : ∀ᵐ w ∂μ, 0 ≤ h w) {c t : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ c) (ht : 0 ≤ t) :
    correction μ h t ≤ (∫ w, h w ∂μ) * max (1 - t / c) 0 := by
  rw [← integral_mul_const]
  refine integral_mono_ae (weighted_kernel_integrable μ h hi (hμ.mono fun _ hw => hw.1) ht)
    (hi.mul_const _) ?_
  filter_upwards [hμ, hn] with w hw hh
  exact mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (survivalKernel_swing hw.1 le_rfl hw.2 ht).1) hh

private theorem correction_zero_tail (μ : Measure ℝ) (h : ℝ → ℝ) {c t : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ c) (ht : c ≤ t) :
    correction μ h t = 0 := by
  calc
    correction μ h t = ∫ _w, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ] with w hw
      have hdiv : 1 ≤ t / w := (le_div_iff₀ hw.1).mpr (by simpa using hw.2.trans ht)
      rw [max_eq_right (sub_nonpos.mpr hdiv), mul_zero]
    _ = 0 := integral_zero _ _

private theorem affine_residual (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c t : ℝ} (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) (ht : t ∈ Icc 0 c) :
    correction Q g t = (1 - t / c) * (∫ w, g w ∂Q) + (t / c) * correction Q g c := by
  let θ := t / c
  have hθ : θ * c = t := div_mul_cancel₀ t hc.ne'
  have hgK := weighted_kernel_integrable Q g hg (hQ.mono fun _ hw => hc.trans_le hw) hc.le
  unfold correction
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hg.const_mul _) (hgK.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hQ] with w hw
  have hwpos := hc.trans_le hw
  rw [max_eq_left (sub_nonneg.mpr ((div_le_one hwpos).mpr (ht.2.trans hw))),
    max_eq_left (sub_nonneg.mpr ((div_le_one hwpos).mpr hw))]
  change g w * (1 - t / w) = (1 - θ) * g w + θ * (g w * (1 - c / w))
  rw [← hθ]
  ring

/-- A single upper cutoff attains every feasible uniform tolerance for a separated signed
residual with the same prescribed mass as the nonnegative correcting profile. -/
theorem exists_signed_uniform_cutoff (μ Q : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (hg : Integrable g Q) (Δ : ℝ≥0) {c : ℝ}
    (hc : 0 < c) (hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ c) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hd : 0 ≤ ∫ w, g w ∂Q) (hcapacity : (∫ w, g w ∂Q) ≤ (Δ : ℝ) * μ.real univ) :
    ∃ q ∈ Icc 0 c, ∃ a ∈ Icc 0 (Δ : ℝ),
      let f : ℝ → ℝ :=
        (Ioi q).indicator (fun _ => (Δ : ℝ)) + ({q} : Set ℝ).indicator (fun _ => a)
      (∫ w, f w ∂μ) = (∫ w, g w ∂Q) ∧
      (∀ k : ℝ → ℝ, Measurable k → (∀ᵐ w ∂μ, 0 ≤ k w ∧ k w ≤ Δ) →
        (∫ w, k w ∂μ) = (∫ w, g w ∂Q) → ∀ ε ≥ 0,
        (∀ t ≥ 0, |correction μ k t - correction Q g t| ≤ ε) →
        ∀ t ≥ 0, |correction μ f t - correction Q g t| ≤ ε) := by
  let d := ∫ w, g w ∂Q
  let ν : Measure ℝ := ENNReal.ofReal d • Measure.dirac c
  have : IsFiniteMeasure ν := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hν : ∀ᵐ w ∂ν, c ≤ w :=
    Measure.ae_smul_measure (by simp [ae_dirac_eq, eventually_pure]) _
  have hνmass : ν.real univ = d := by
    simp [ν, Measure.real_def, d, hd]
  have href (t : ℝ) :
      correction ν (fun _ => 1) t = d * max (1 - t / c) 0 := by
    unfold correction ν
    rw [integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul, integral_dirac]
    simp only [one_mul, d]
  obtain ⟨q, hq, a, ha, hfMass, hopt⟩ :=
    exists_optimal_cutoff μ ν Δ hc hμ hν (hνmass ▸ hcapacity)
  let f : ℝ → ℝ :=
    (Ioi q).indicator (fun _ => (Δ : ℝ)) + ({q} : Set ℝ).indicator (fun _ => a)
  change (∫ w, f w ∂μ) = ν.real univ at hfMass
  have hfM : Measurable f :=
    (measurable_const.indicator measurableSet_Ioi).add
      (measurable_const.indicator (measurableSet_singleton q))
  have hfB : ∀ᵐ w ∂μ, 0 ≤ f w ∧ f w ≤ Δ := by
    apply ae_of_all
    intro w
    rcases lt_trichotomy w q with h | rfl | h
    · simp [f, not_lt_of_gt h, h.ne, Δ.coe_nonneg]
    · simpa [f] using ha
    · simp [f, h, h.ne', Δ.coe_nonneg]
  have hfI := capped_integrable μ f hfM Δ hfB
  refine ⟨q, hq, a, ha, hfMass.trans hνmass, ?_⟩
  intro k hkM hkB hkMass ε hε hbound t ht
  change |correction μ f t - correction Q g t| ≤ ε
  by_cases htc : c ≤ t
  · simpa only [correction_zero_tail μ k hμ htc, correction_zero_tail μ f hμ htc] using
      hbound t ht
  have htmem : t ∈ Icc 0 c := ⟨ht, le_of_not_ge htc⟩
  have hfUpper := correction_le_at_cutoff μ f hfI (hfB.mono fun _ hw => hw.1) hμ ht
  rw [hfMass, hνmass] at hfUpper
  have hkUpper := correction_le_at_cutoff μ k (capped_integrable μ k hkM Δ hkB)
    (hkB.mono fun _ hw => hw.1) hμ ht
  rw [hkMass] at hkUpper
  have hcmp := hopt k hkM hkB (hkMass.trans hνmass.symm) t ht
  change |correction μ f t - correction ν (fun _ => 1) t| ≤
    |correction μ k t - correction ν (fun _ => 1) t| at hcmp
  rw [href, abs_of_nonpos (sub_nonpos.mpr hfUpper),
    abs_of_nonpos (sub_nonpos.mpr hkUpper)] at hcmp
  have horder : correction μ k t ≤ correction μ f t := by linarith
  have hcBound := hbound c hc.le
  rw [correction_zero_tail μ k hμ le_rfl, zero_sub, abs_neg] at hcBound
  have htheta0 : 0 ≤ t / c := div_nonneg ht hc.le
  have htheta1 : t / c ≤ 1 := (div_le_one hc).mpr htmem.2
  rw [max_eq_left (sub_nonneg.mpr htheta1)] at hfUpper
  have hchord := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hcBound) htheta0
  have hb := mul_le_mul_of_nonneg_right htheta1 hε
  apply abs_le.mpr
  refine ⟨(neg_le_of_abs_le (hbound t ht)).trans (by linarith), ?_⟩
  rw [affine_residual Q g hg hc hQ htmem]
  dsimp [d] at hfUpper
  linarith

end CostTransport.SignedSurvivalUniform
