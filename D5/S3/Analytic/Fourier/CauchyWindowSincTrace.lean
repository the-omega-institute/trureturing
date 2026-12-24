/- GID: D5/S3/Analytic/Fourier/CauchyWindowSincTrace
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyWindowSincTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive-frequency energy bound for shifted sinc-square profiles in the Cauchy window. -/

import D5.S3.Analytic.Fourier.CauchyWindowDeficit
import D5.S3.TotalVariation.Asymptotics.StatLeanFourierCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! A positive-frequency lower bound for a shifted sinc square. -/

open MeasureTheory Set Filter

namespace D5.S3.Analytic.Fourier.CauchyWindowSincTrace

open private shifted_energy_ge_symm_band from D5.S3.Analytic.Fourier.CauchyWindowDeficit
open D5.S3.Analytic.Fourier.ExponentialWindowComparison (density)
open private energy from D5.S3.Analytic.Fourier.ExponentialWindowComparison

private theorem sinc_sq_band_mass {R : ℝ} (hR : 0 < R) :
    Real.pi - 2 / R ≤ ∫ x in Icc (-R) R, Real.sinc x ^ 2 := by
  let g : ℝ → ℝ := fun x => Real.sinc x ^ 2
  have hae : g =ᵐ[volume] fun x => (Real.sin x / x) ^ 2 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
    rw [show g x = Real.sinc x ^ 2 from rfl, Real.sinc_of_ne_zero (by simpa using hx)]
  have hi : Integrable g := StatLean.HypothesisTesting.integrable_sin_div_sq.congr hae.symm
  have hmass : (∫ x, g x) = Real.pi :=
    (integral_congr_ae hae).trans StatLean.HypothesisTesting.integral_sin_div_sq
  have hmajor : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have htail : (∫ x in Ioi R, g x) ≤ 1 / R := by
    calc
      _ ≤ ∫ x in Ioi R, x ^ (-2 : ℝ) := by
        refine setIntegral_mono_on hi.integrableOn hmajor measurableSet_Ioi ?_
        intro x hx
        have hx₀ := hR.trans (mem_Ioi.mp hx)
        rw [show g x = Real.sinc x ^ 2 from rfl, Real.sinc_of_ne_zero hx₀.ne',
          div_pow, Real.rpow_neg hx₀.le, Real.rpow_two, ← one_div]
        exact div_le_div_of_nonneg_right (Real.sin_sq_le_one x) (sq_nonneg x)
      _ = 1 / R := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) hR]
        norm_num [Real.rpow_neg_one, one_div]
  have hreflect : (∫ x in Iio (-R), g x) = ∫ x in Ioi R, g x := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp [g, Real.sinc_neg]
  have hleft : Disjoint (Iio (-R)) (Icc (-R) R) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (mem_Icc.mp hy).1) hx
  have hright : Disjoint (Iic R) (Ioi R) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (mem_Iic.mp hx)) (mem_Ioi.mp hy)
  have hsplit := setIntegral_union hleft measurableSet_Icc hi.integrableOn hi.integrableOn
  rw [Iio_union_Icc_eq_Iic (by linarith), hreflect] at hsplit
  have hall := setIntegral_union hright measurableSet_Ioi hi.integrableOn hi.integrableOn
  rw [Iic_union_Ioi, MeasureTheory.setIntegral_univ, hmass, hsplit] at hall
  change Real.pi - 2 / R ≤ ∫ x in Icc (-R) R, g x
  rw [show 2 / R = 2 * (1 / R) by ring]
  linarith only [hall, htail]

/-- A shifted sinc square retains the mass of its symmetric band, up to an explicit tail loss. -/
theorem shifted_sinc_sq_energy_ge {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    r * Real.exp (-r * R) * (Real.pi - 2 / R) ≤
      ∫ s in Ioi (0 : ℝ), r * Real.exp (-r * s) * Real.sinc (s - R) ^ 2 := by
  have hband := shifted_energy_ge_symm_band hr hR (Real.continuous_sinc.pow 2)
    (fun _ => sq_nonneg _) (fun t => by
      change Real.sinc t ^ 2 ≤ 1
      rw [← sq_abs (Real.sinc t)]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one t))
    (fun t => by
      change Real.sinc (-t) ^ 2 = Real.sinc t ^ 2
      rw [Real.sinc_neg])
  have hweight : 0 ≤ r * Real.exp (-r * R) := by positivity
  exact (mul_le_mul_of_nonneg_left (sinc_sq_band_mass hR) hweight).trans hband

end D5.S3.Analytic.Fourier.CauchyWindowSincTrace
