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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Differential intertwining in the separated Cauchy chart -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyDifferentialKernel

noncomputable section

/-- The divergence-form differential expression with leading coefficient `P` and potential `V`. -/
def differential (P V f : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (fun x => P x * deriv f x) z + V z * f z

/-- The monic polynomial with the four endpoints as roots. -/
def endpointQuartic (r s t v z : ℝ) : ℝ :=
  (z - r) * (z - s) * (z - t) * (z - v)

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

private theorem physical_kernel_intertwines (r s t v u w : ℝ) (h : w - u ≠ 0) :
    let P := endpointQuartic r s t v
    let V := fun z => 2 * (z - (r + s + t + v) / 4) ^ 2
    differential P V (fun z => (w - z)⁻¹) u =
      differential P V (fun z => (z - u)⁻¹) w := by
  dsimp only
  have hu : (fun z : ℝ => (w - z)⁻¹) = fun z => (w + (-1) * z)⁻¹ := by
    ext z
    rw [neg_one_mul, sub_eq_add_neg]
  have hw : (fun z : ℝ => (z - u)⁻¹) = fun z => (-u + 1 * z)⁻¹ := by
    ext z
    rw [one_mul, add_comm, sub_eq_add_neg]
  rw [hu, hw, differential_affine_inv, differential_affine_inv] <;>
    try first | (unfold endpointQuartic; fun_prop) | simpa [sub_eq_add_neg, add_comm] using h
  unfold endpointQuartic
  simp (disch := fun_prop) only [neg_one_mul, one_mul, ← sub_eq_add_neg,
    add_comm (-u) w, deriv_fun_mul, deriv_sub_const, deriv_id'', neg_one_sq]
  -- Clearing the common denominator gives the quartic cancellation in Section 1.
  congr 1
  ring

/-- The normalized Cauchy kernel in the affine output and reciprocal input coordinates. -/
def chartKernel (a p y : ℝ) : ℝ := (1 + a * p * y)⁻¹

/-- Pointwise intertwining on the normalized rectangle from Appendix H, Section 1.
The two expressions have been shifted by the common scalar and are written before division
by the common positive factor `d * (d + m)`. -/
theorem chartKernel_intertwines {a d m p y : ℝ} (ha : 0 < a) (hd : 0 < d) (hm : 0 < m)
    (hp : p ∈ Set.Ioo (1 : ℝ) 2) (hy : y ∈ Set.Ioo (d + m)⁻¹ d⁻¹) :
    let outputP := fun z => (z - 1) * (z - 2) * (d + a * z) * (d + m + a * z)
    let inputP := fun z => (d * z - 1) * ((d + m) * z - 1) * (1 + a * z) * (1 + 2 * a * z)
    let outputV := fun z => a * (2 * d + m) * (z - 3 / 4) + 2 * a ^ 2 * (z - 3 / 4) ^ 2
    let inputV := fun z =>
      3 * a * (d * (d + m) * z - (2 * d + m) / 4) +
        a ^ 2 * (4 * d * (d + m) * z ^ 2 - 2 * (2 * d + m) * z + 9 / 8)
    differential outputP outputV (fun z => chartKernel a z y) p =
      differential inputP inputV (chartKernel a p) y := by
  dsimp only
  have hy_pos : 0 < y := (inv_pos.mpr (add_pos hd hm)).trans hy.1
  have hy_ne := hy_pos.ne'
  have hden_pos : 0 < 1 + a * p * y := by
    have hp_pos : 0 < p := zero_lt_one.trans hp.1
    nlinarith [mul_pos (mul_pos ha hp_pos) hy_pos]
  have hden := hden_pos.ne'
  let u := a * (2 - p)
  let w := 2 * a + y⁻¹
  have hgap : w - u = (1 + a * p * y) / y := by
    dsimp [w, u]
    field_simp
    ring
  have hsep : w - u ≠ 0 := by rw [hgap]; exact div_ne_zero hden hy_ne
  have hphysical := physical_kernel_intertwines 0 a (d + 2 * a) (d + m + 2 * a) u w hsep
  dsimp only at hphysical
  have hu : (fun z => (w - z)⁻¹) = fun z => (w + (-1) * z)⁻¹ := by
    ext z
    rw [neg_one_mul, sub_eq_add_neg]
  have hw : (fun z => (z - u)⁻¹) = fun z => (-u + 1 * z)⁻¹ := by
    ext z
    rw [one_mul, add_comm, sub_eq_add_neg]
  rw [hu, hw, differential_affine_inv, differential_affine_inv] at hphysical <;>
    try first | (unfold endpointQuartic; fun_prop) | simpa [sub_eq_add_neg, add_comm] using hsep
  have hchart : (fun z => chartKernel a z y) = fun z => (1 + (a * y) * z)⁻¹ := by
    ext z
    simp only [chartKernel]
    rw [mul_right_comm a z y]
  rw [hchart, differential_affine_inv, show chartKernel a p = fun z => (1 + (a * p) * z)⁻¹
      from rfl, differential_affine_inv] <;>
    try first | fun_prop | simpa [mul_right_comm a p y] using hden
  unfold endpointQuartic at hphysical
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_sub_const,
    deriv_const_mul_id, deriv_id'', deriv_const] at hphysical ⊢
  rw [mul_right_comm a y p]
  have hleft : w + -1 * u = w - u := by ring
  have hright : -u + 1 * w = w - u := by ring
  rw [hleft, hright, hgap] at hphysical
  dsimp [u, w] at hphysical
  -- The normalized difference equals the physical difference divided by the input weight y.
  apply sub_eq_zero.mp
  linear_combination (norm := (field_simp [hden, hy_ne]; ring)) hphysical / y

end

end D5.S3.Analytic.Fourier.CauchyDifferentialKernel
