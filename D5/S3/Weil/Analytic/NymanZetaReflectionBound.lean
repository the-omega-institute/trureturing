/- GID: D5/S3/Weil/Analytic/NymanZetaReflectionBound
   generality: G
   mirror-B: D5/B/S3/Weil/Analytic/NymanZetaReflectionBound
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform control of the reflected zeta factor near the critical line. -/

import D5.S3.Weil.ZetaExplicit.GammaRBracket
import D5.S3.Weil.ZetaExplicit.XiLogDeriv
import D5.S3.Weil.ZetaGamma.GammaStirlingVert
import D5.S3.Weil.ZetaSeam.ZetaReflect
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv

/-! The horizontal logarithmic derivative estimates the Gamma factor in the zeta reflection. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.Analytic.NymanZetaReflectionBound

open Complex
open scoped ComplexConjugate RealInnerProductSpace

private theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun y => Real.log ‖f y‖) (f' / f x).re x := by
  have hNorm : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hd := (hf.norm_sq.log (pow_ne_zero 2 hNorm)).const_mul (1 / 2 : ℝ)
  convert hd using 1
  · funext y
    rw [Real.log_pow]
    ring
  · rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    change (f' / f x).re = (1 / 2 : ℝ) * (2 * (f' * conj (f x)).re / ‖f x‖ ^ 2)
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring

private theorem gammaOnLine_hasDerivAt_log_norm (t a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun u : ℝ => Real.log ‖Gammaℝ ((u : ℂ) + (t : ℂ) * I)‖)
      (logDeriv Gammaℝ ((a : ℂ) + (t : ℂ) * I)).re a := by
  have ha' : 0 < ((a : ℂ) + (t : ℂ) * I).re := by simpa using ha
  have hf := (Zeta23.WeilEF.differentiableAt_Gammaℝ ha').hasDerivAt.comp
    (a : ℂ) ((hasDerivAt_id (a : ℂ)).add_const ((t : ℂ) * I))
  have hfR := hf.comp_ofReal
  simp only [mul_one, id_eq] at hfR
  simpa only [logDeriv_apply, Function.comp_apply] using
    hasDerivAt_log_norm hfR (Gammaℝ_ne_zero_of_re_pos ha')

end D5.S3.Weil.Analytic.NymanZetaReflectionBound
