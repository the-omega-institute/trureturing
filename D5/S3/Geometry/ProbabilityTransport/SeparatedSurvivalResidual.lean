/- GID: D5/S3/Geometry/ProbabilityTransport/SeparatedSurvivalResidual
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/SeparatedSurvivalResidual
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Separated time support makes the prescribed residual tolerance an endpoint and tail test. -/

import D5.S3.Geometry.ProbabilityTransport.PrescribedSurvivalResidual

namespace CostTransport.SeparatedSurvivalResidual

open MeasureTheory
open scoped NNReal
open CostTransport.ReciprocalMomentCorrection CostTransport.GlobalSurvivalQuantization
open CostTransport.PrescribedSurvivalResidual

private theorem residual_affine (Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c t : ℝ} (hc : 0 < c) (ht : t ≤ c) (hs : ∀ᵐ w ∂Q, c ≤ w) :
    correction Q g t = (∫ w, g w ∂Q) - t * (∫ w, w⁻¹ * g w ∂Q) := by
  have hinv : ∀ᵐ w ∂Q, ‖w⁻¹‖ ≤ c⁻¹ := by
    filter_upwards [hs] with w hw
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans hw))]
    exact (inv_le_inv₀ (hc.trans_le hw) hc).mpr hw
  have hweighted := hg.bdd_mul measurable_inv.aestronglyMeasurable hinv
  rw [← integral_const_mul, ← integral_sub hg (hweighted.const_mul t)]
  apply integral_congr_ae
  filter_upwards [hs] with w hw
  have hkernel := (div_le_one (hc.trans_le hw)).mpr (ht.trans hw)
  rw [max_eq_left (sub_nonneg.mpr hkernel), div_eq_mul_inv]
  ring

/-- The fixed residual at zero and after the cutoff decides feasibility. -/
theorem admissible_iff_cutoff_tests (P Q : Measure ℝ) (g : ℝ → ℝ) (hg : Integrable g Q)
    {c : ℝ} (hc : 0 < c) (hP : ∀ᵐ w ∂P, 0 < w ∧ w ≤ c)
    (hQ : ∀ᵐ w ∂Q, c ≤ w) (Δ : ℝ≥0) {pos neg e : ℝ}
    (hp : 0 ≤ pos) (hn : 0 ≤ neg) :
    (admissibleWithResidual P (correction Q g) Δ pos neg e).Nonempty ↔
      |correction Q g 0| ≤ e ∧ ∀ t ≥ c, |correction Q g t| ≤ e := by
  constructor
  · rintro ⟨f, hf, hbound⟩
    have hz : correction P f 0 = 0 := by
      convert hf.2.2.1 using 1
      simp [correction]
    refine ⟨by simpa [hz] using hbound 0 le_rfl, ?_⟩
    intro t ht
    have hz' : correction P f t = 0 := by
      calc
        correction P f t = ∫ _w, (0 : ℝ) ∂P := by
          apply integral_congr_ae
          filter_upwards [hP] with w hw
          have htw : 1 ≤ t / w := (le_div_iff₀ hw.1).mpr (by simpa using hw.2.trans ht)
          rw [max_eq_right (sub_nonpos.mpr htw), mul_zero]
        _ = 0 := integral_zero _ _
    simpa [hz'] using hbound t (hc.le.trans ht)
  · rintro ⟨h0, htail⟩
    refine ⟨fun _ => 0, ⟨aemeasurable_const, ae_of_all _ (fun _ => by simp),
      by simp, by simpa using hp, by simpa using hn⟩, ?_⟩
    intro t ht
    simp only [correction, zero_mul, integral_zero, add_zero]
    change |correction Q g t| ≤ e
    by_cases htc : c ≤ t
    · exact htail t htc
    have htc' := (le_of_not_ge htc)
    let θ := t / c
    have hθ0 : 0 ≤ θ := div_nonneg ht hc.le
    have hθ1 : θ ≤ 1 := (div_le_one hc).mpr htc'
    have hb : θ * c = t := div_mul_cancel₀ _ hc.ne'
    have haff : correction Q g t = (1 - θ) * correction Q g 0 + θ * correction Q g c := by
      rw [residual_affine Q g hg hc htc' hQ, residual_affine Q g hg hc hc.le hQ,
        residual_affine Q g hg hc le_rfl hQ]
      calc
        _ = (∫ w, g w ∂Q) - (θ * c) * (∫ w, w⁻¹ * g w ∂Q) := by rw [hb]
        _ = _ := by ring
    rw [haff]
    calc
      _ ≤ |(1 - θ) * correction Q g 0| + |θ * correction Q g c| := abs_add_le _ _
      _ ≤ (1 - θ) * e + θ * e := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_mul, abs_of_nonneg hθ0]
        exact add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (htail c le_rfl) hθ0)
      _ = e := by ring

end CostTransport.SeparatedSurvivalResidual
