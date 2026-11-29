/- GID: D5/S3/Analytic/Hyperbolic/RealTanhNonneg
   generality: G
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:analytic-proof-without-separate-computational-evidence)
   anchors: []
   utility: none
   digest: The real hyperbolic tangent is nonnegative on nonnegative inputs. -/

import OmegaBuild.Commands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

compile_only_with_mathlib

namespace D5.S3.Analytic.Hyperbolic.RealTanhNonneg

/-- Nonnegativity of the real hyperbolic tangent for the Wu and Wilson bounds. -/
theorem tanh_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ Real.tanh h := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hh) (Real.cosh_pos h).le

end D5.S3.Analytic.Hyperbolic.RealTanhNonneg
