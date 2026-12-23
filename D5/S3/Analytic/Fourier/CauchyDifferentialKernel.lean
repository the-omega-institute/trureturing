/- GID: D5/S3/Analytic/Fourier/CauchyDifferentialKernel
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyDifferentialKernel
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Pointwise differential intertwining for the separated Cauchy kernel and its chart. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Differential intertwining in the separated Cauchy chart -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyDifferentialKernel

noncomputable section

/-- The divergence-form differential expression with leading coefficient `P` and potential `V`. -/
def differential (P V f : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (fun x => P x * deriv f x) z + V z * f z

private theorem differential_affine_inv
    (P V : ℝ → ℝ) (c b z : ℝ) (hP : DifferentiableAt ℝ P z) (hz : c + b * z ≠ 0) :
    differential P V (fun x => (c + b * x)⁻¹) z =
      (2 * b ^ 2 * P z - b * (c + b * z) * deriv P z + (c + b * z) ^ 2 * V z) /
        (c + b * z) ^ 3 := by
  have affine (x : ℝ) : HasDerivAt (fun x => c + b * x) b x := by
    simpa using (HasDerivAt.const_add c ((hasDerivAt_id x).const_mul b))
  have inverse (x : ℝ) (hx : c + b * x ≠ 0) :
      HasDerivAt (fun x => (c + b * x)⁻¹) (-b / (c + b * x) ^ 2) x :=
    (affine x).inv hx
  have hn : ∀ᶠ x in nhds z, c + b * x ≠ 0 :=
    (affine z).continuousAt.eventually_ne hz
  have hfirst : HasDerivAt (deriv (fun x => (c + b * x)⁻¹))
      (2 * b ^ 2 / (c + b * z) ^ 3) z := by
    have h := (((affine z).fun_pow 2).fun_inv (pow_ne_zero 2 hz)).const_mul (-b)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (hn.mono fun x hx => ?_)
    · field_simp
      <;> ring
    · rw [(inverse x hx).deriv, div_eq_mul_inv]
  unfold differential
  rw [deriv_fun_mul hP hfirst.differentiableAt, hfirst.deriv, (inverse z hz).deriv]
  field_simp
  <;> ring

/-- The normalized Cauchy kernel in the affine output and reciprocal input coordinates. -/
def chartKernel (a p y : ℝ) : ℝ := (1 + a * p * y)⁻¹

/-- Pointwise intertwining in the normalized Cauchy chart away from the pole.
On the physical rectangle of Appendix H, Section 1, the coefficients include the
common scalar subtraction and retain the common factor `d * (d + m)`. -/
theorem chartKernel_intertwines {a d m p y : ℝ} (hden : 1 + a * p * y ≠ 0) :
    let outputP := fun z => (z - 1) * (z - 2) * (d + a * z) * (d + m + a * z)
    let inputP := fun z => (d * z - 1) * ((d + m) * z - 1) * (1 + a * z) * (1 + 2 * a * z)
    let outputV := fun z => a * (2 * d + m) * (z - 3 / 4) + 2 * a ^ 2 * (z - 3 / 4) ^ 2
    let inputV := fun z =>
      3 * a * (d * (d + m) * z - (2 * d + m) / 4) +
        a ^ 2 * (4 * d * (d + m) * z ^ 2 - 2 * (2 * d + m) * z + 9 / 8)
    differential outputP outputV (fun z => chartKernel a z y) p =
      differential inputP inputV (chartKernel a p) y := by
  dsimp only
  have hchart : (fun z => chartKernel a z y) = fun z => (1 + (a * y) * z)⁻¹ := by
    ext z
    simp only [chartKernel, mul_right_comm a z y]
  have houtput : 1 + (a * y) * p ≠ 0 := by
    simpa only [mul_right_comm a y p] using hden
  rw [hchart, differential_affine_inv _ _ _ _ _ (by fun_prop) houtput,
    show chartKernel a p = (fun z => (1 + (a * p) * z)⁻¹) from rfl,
    differential_affine_inv _ _ _ _ _ (by fun_prop) hden]
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_sub_const,
    deriv_const_mul_id, deriv_id'', deriv_const]
  -- The two expressions have the same denominator and polynomial numerator.
  rw [mul_right_comm a y p]
  congr 1
  ring

end

end D5.S3.Analytic.Fourier.CauchyDifferentialKernel
