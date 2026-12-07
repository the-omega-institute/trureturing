/- GID: D5/S3/ConceptDynamics/Experiment/CommonGainRatios
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/CommonGainRatios
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact joint ratio feasibility at the minimum common gain. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Experiment.CommonGainRatios

/-- All ratios use the same observed reference. Scaling every error by the
ratio of the gain floor to the actual gain preserves that shared reference
after rescaling and keeps every absolute error inside its original cap. -/
theorem compatible_iff {I : Type*} (numerator ratio cap : I → ℝ)
    (reference refCap gainFloor : ℝ)
    (hgain : 0 < gainFloor) (hrefCap : 0 ≤ refCap)
    (hclear : refCap < gainFloor * reference) :
    (∃ (gain refError : ℝ) (error : I → ℝ), gainFloor ≤ gain ∧
      |refError| ≤ refCap ∧ (∀ i, |error i| ≤ cap i) ∧
      ∀ i, ratio i = (gain * numerator i + error i) / (gain * reference + refError)) ↔
    ∃ observedReference : ℝ,
      |observedReference - gainFloor * reference| ≤ refCap ∧
      ∀ i, |ratio i * observedReference - gainFloor * numerator i| ≤ cap i := by
  have hreference : 0 < reference := by
    by_contra! h
    have hproduct := mul_nonpos_of_nonneg_of_nonpos hgain.le h
    exact (hrefCap.trans_lt hclear).not_ge hproduct
  constructor
  · rintro ⟨gain, refError, error, hfloor, herrorRef, herror, hratio⟩
    have hg : 0 < gain := hgain.trans_le hfloor
    have hden : 0 < gain * reference + refError := by
      have hrefOrder := mul_le_mul_of_nonneg_right hfloor hreference.le
      have hrefLower := (abs_le.mp herrorRef).1
      linarith
    let scale := gainFloor / gain
    have hscale₀ : 0 ≤ scale := div_nonneg hgain.le hg.le
    have hscale₁ : scale ≤ 1 := (div_le_one hg).mpr hfloor
    have hscaleGain : scale * gain = gainFloor := div_mul_cancel₀ gainFloor hg.ne'
    have hscaled (e bound : ℝ) (he : |e| ≤ bound) : |scale * e| ≤ bound := by
      rw [abs_mul, abs_of_nonneg hscale₀]
      exact (mul_le_mul_of_nonneg_right hscale₁ (abs_nonneg e)).trans_eq
        (one_mul |e|) |>.trans he
    let observed := scale * (gain * reference + refError)
    refine ⟨observed, ?_, ?_⟩
    · have hdiff : observed - gainFloor * reference = scale * refError := by
        calc
          observed - gainFloor * reference =
              (scale * gain) * reference - gainFloor * reference + scale * refError := by
                dsimp [observed]
                ring
          _ = scale * refError := by rw [hscaleGain, sub_self, zero_add]
      rw [hdiff]
      exact hscaled refError refCap herrorRef
    · intro i
      have hread : ratio i * (gain * reference + refError) =
          gain * numerator i + error i := (eq_div_iff hden.ne').mp (hratio i)
      have hdiff : ratio i * observed - gainFloor * numerator i = scale * error i := by
        calc
          ratio i * observed - gainFloor * numerator i =
              scale * (ratio i * (gain * reference + refError)) - gainFloor * numerator i := by
                dsimp [observed]
                ring
          _ = (scale * gain) * numerator i - gainFloor * numerator i + scale * error i := by
                rw [hread]
                ring
          _ = scale * error i := by rw [hscaleGain, sub_self, zero_add]
      rw [hdiff]
      exact hscaled (error i) (cap i) (herror i)
  · rintro ⟨observed, hobs, hnum⟩
    have hobsPos : 0 < observed := by
      have hlower := (abs_le.mp hobs).1
      linarith
    refine ⟨gainFloor, observed - gainFloor * reference,
      fun i => ratio i * observed - gainFloor * numerator i, le_rfl, hobs, hnum, ?_⟩
    intro i
    have hden : gainFloor * reference + (observed - gainFloor * reference) = observed := by
      ring
    rw [hden]
    apply (eq_div_iff hobsPos.ne').mpr
    ring

end D5.S3.ConceptDynamics.Experiment.CommonGainRatios
