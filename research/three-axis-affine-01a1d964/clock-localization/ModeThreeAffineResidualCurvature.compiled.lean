module

import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differential identities for the mode-three residual on an affine line. -/

set_option autoImplicit false
noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.ModeThreeAffineResidualCurvature

open Real Filter
open scoped Topology

@[expose] public def residual (x y : ℝ) : ℝ :=
  y * (log 2 + log x - log (x + 1)) - (log 3 + log x - log (x + y))

private def A (x : ℝ) : ℝ :=
  log 2 + log x - log (x + 1)

private def affineDerivative (s b x : ℝ) : ℝ :=
  s * A x + (s * x + b) * (x⁻¹ - (x + 1)⁻¹) -
    (x⁻¹ - (1 + s) / (x + (s * x + b)))

private theorem hasDerivAt_A {x : ℝ} (hx : 0 < x) :
    HasDerivAt A (x⁻¹ - (x + 1)⁻¹) x := by
  have hlogShift := (((hasDerivAt_id x).add_const (1 : ℝ)).log
    (show x + 1 ≠ 0 by positivity))
  convert ((hasDerivAt_log hx.ne').const_add (log 2)).sub hlogShift using 1
  · funext t
    rfl
  · simp [one_div]

private theorem affine_deriv {s b x : ℝ} (hx : 0 < x) (harg : 0 < x + (s * x + b)) :
    HasDerivAt (fun t => residual t (s * t + b)) (affineDerivative s b x) x := by
  have haff : HasDerivAt (fun t : ℝ => s * t + b) s x :=
    (hasDerivAt_const_mul (x := x) s).add_const b
  have hlinear := (hasDerivAt_id x).add haff
  have hlog := hlinear.log harg.ne'
  have h := (haff.mul (hasDerivAt_A hx)).sub
    (((hasDerivAt_log hx.ne').const_add (log 3)).sub hlog)
  convert h using 1
  · funext t
    rfl
  · rfl

private theorem affine_derivative_deriv {s b x : ℝ} (hx : 0 < x)
    (hy : 0 ≤ s * x + b) :
    HasDerivAt (affineDerivative s b)
      (2 * s * (x⁻¹ - (x + 1)⁻¹) +
        (s * x + b) * (-(x ^ 2)⁻¹ + ((x + 1) ^ 2)⁻¹) +
        (x ^ 2)⁻¹ - (1 + s) ^ 2 / (x + (s * x + b)) ^ 2) x := by
  have hx1 : 0 < x + 1 := by positivity
  have harg : 0 < x + (s * x + b) := add_pos_of_pos_of_nonneg hx hy
  have hd₀ : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := by
    convert (hasDerivAt_id x).inv hx.ne' using 1
    all_goals first | rfl | funext t <;> rfl | simp [one_div, neg_div]
  have hd₁ : HasDerivAt (fun t : ℝ => (t + 1)⁻¹) (-((x + 1) ^ 2)⁻¹) x := by
    convert ((hasDerivAt_id x).add_const (1 : ℝ)).inv hx1.ne' using 1
    all_goals first | rfl | funext t <;> rfl | simp [one_div, neg_div]
  have haff : HasDerivAt (fun t : ℝ => s * t + b) s x :=
    (hasDerivAt_const_mul (x := x) s).add_const b
  have hdarg := (((hasDerivAt_id x).add haff).inv harg.ne').const_mul (1 + s)
  have h := (((hasDerivAt_A hx).const_mul s).add (haff.mul (hd₀.sub hd₁))).sub
    (hd₀.sub hdarg)
  convert h using 1
  · funext t
    simp only [affineDerivative, id_eq, div_eq_mul_inv, Pi.sub_apply, Pi.mul_apply,
      Pi.inv_apply, Pi.add_apply]
  · simp only [id_eq, div_eq_mul_inv, Pi.add_apply, Pi.sub_apply]
    ring

/-- The second derivative splits into the fixed-height curvature, a mixed term,
and a nonpositive square term. This uses only the explicit logarithmic residual. -/
public theorem affine_residual_second_derivative {s b x : ℝ} (hx : 0 < x)
    (hy : 0 ≤ s * x + b) :
    let y := s * x + b
    deriv (deriv (fun t => residual t (s * t + b))) x =
      -(y * (y - 1) / (x * (x + 1) * (x + y))) *
        (x⁻¹ + (x + 1)⁻¹ + (x + y)⁻¹) +
      2 * s * ((x * (2 * y - 1) + y ^ 2) /
        (x * (x + 1) * (x + y) ^ 2)) - s ^ 2 / (x + y) ^ 2 := by
  dsimp only
  have hnear : (fun t => deriv (fun u => residual u (s * u + b)) t) =ᶠ[nhds x]
      affineDerivative s b := by
    have hxp : ∀ᶠ t : ℝ in nhds x, 0 < t := eventually_gt_nhds hx
    have hX : Continuous (fun t : ℝ => t + (s * t + b)) :=
      continuous_id.add ((continuous_const.mul continuous_id).add continuous_const)
    have harg : 0 < x + (s * x + b) := add_pos_of_pos_of_nonneg hx hy
    have hnearArg := (hX.continuousAt (x := x)).eventually (eventually_gt_nhds harg)
    filter_upwards [hxp, hnearArg] with t ht hT
    exact (affine_deriv ht hT).deriv
  rw [hnear.deriv_eq, (affine_derivative_deriv hx hy).deriv]
  let y := s * x + b
  change 2 * s * (x⁻¹ - (x + 1)⁻¹) + y * (-(x ^ 2)⁻¹ + ((x + 1) ^ 2)⁻¹) +
    (x ^ 2)⁻¹ - (1 + s) ^ 2 / (x + y) ^ 2 = _
  have hx1 : 0 < x + 1 := by positivity
  have hxy : 0 < x + y := add_pos_of_pos_of_nonneg hx hy
  field_simp [hx.ne', hx1.ne', hxy.ne']
  ring

/-- Across a bounded height range a sufficiently flat line retains an explicit
negative curvature in the mode-three residual. -/
public theorem affine_residual_second_derivative_le {s b x K : ℝ} (hx : 1 ≤ x)
    (hy₁ : 4 / 3 ≤ s * x + b) (hy₂ : s * x + b ≤ 2)
    (hs : |s| ≤ K / x ^ 3) (hxK : 378 * K ≤ x ^ 2) :
    deriv (deriv (fun t => residual t (s * t + b))) x ≤ -(1 / (27 * x ^ 4)) := by
  let y := s * x + b
  let D := x * (x + 1) * (x + y)
  let E := x * (x + 1) * (x + y) ^ 2
  let T := x * (2 * y - 1) + y ^ 2
  let q := y * (y - 1) / D
  let v := T / E
  let S := x⁻¹ + (x + 1)⁻¹ + (x + y)⁻¹
  change 4 / 3 ≤ y at hy₁
  change y ≤ 2 at hy₂
  have hx0 : 0 < x := by linarith only [hx]
  have hy0 : 0 ≤ y := by linarith only [hy₁]
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hDupper : D ≤ 6 * x ^ 3 := calc
    D ≤ x * (2 * x) * (3 * x) := by
      dsimp only [D]
      gcongr
      · linarith only [hx]
      · linarith only [hx, hy₂]
    _ = _ := by ring
  have hheight : 4 / 9 ≤ y * (y - 1) := calc
    (4 / 9 : ℝ) = (4 / 3) * (1 / 3) := by norm_num
    _ ≤ _ := mul_le_mul hy₁ (by linarith only [hy₁]) (by norm_num) hy0
  have hq : 2 / (27 * x ^ 3) ≤ q := calc
    _ = (4 / 9) / (6 * x ^ 3) := by ring
    _ ≤ (4 / 9) / D := div_le_div_of_nonneg_left (by norm_num) hD hDupper
    _ ≤ q := div_le_div_of_nonneg_right hheight hD.le
  have hS : x⁻¹ ≤ S := by
    dsimp only [S]
    have hx1 : 0 < x + 1 := by positivity
    have hxy : 0 < x + y := by positivity
    linarith only [(inv_pos.mpr hx1).le, (inv_pos.mpr hxy).le]
  have hfixed : 2 / (27 * x ^ 4) ≤ q * S := calc
    _ = (2 / (27 * x ^ 3)) * x⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul hq hS (by positivity) (by positivity)
  have hTpos : 0 ≤ T := by
    dsimp only [T]
    exact add_nonneg (mul_nonneg hx0.le (by linarith only [hy₁])) (sq_nonneg y)
  have hTbound : T ≤ 7 * x := by
    have hlinear := mul_le_mul_of_nonneg_left (show 2 * y - 1 ≤ 3 by linarith only [hy₂]) hx0.le
    have hsq := pow_le_pow_left₀ hy0 hy₂ 2
    dsimp only [T]
    nlinarith only [hlinear, hsq, hx]
  have hlower : x ^ 4 ≤ E := calc
    x ^ 4 = x * x * x ^ 2 := by ring
    _ ≤ E := by
      dsimp only [E]
      have hxxy : x ≤ x + y := le_add_of_nonneg_right hy0
      gcongr
      exact le_add_of_nonneg_right zero_le_one
  have hv0 : 0 ≤ v := div_nonneg hTpos hE.le
  have hv : v ≤ 7 / x ^ 3 := calc
    v ≤ (7 * x) / E := div_le_div_of_nonneg_right hTbound hE.le
    _ ≤ (7 * x) / x ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hlower
    _ = _ := by field_simp
  have hKX : 0 ≤ K / x ^ 3 := (abs_nonneg s).trans hs
  have hcross : 2 * s * v ≤ 1 / (27 * x ^ 4) := calc
    _ ≤ (2 * (K / x ^ 3)) * (7 / x ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((le_abs_self s).trans hs) (by norm_num)) hv hv0
        (mul_nonneg (by norm_num) hKX)
    _ = (14 * K) / x ^ 6 := by ring
    _ ≤ (x ^ 2 / 27) / x ^ 6 := div_le_div_of_nonneg_right (by linarith only [hxK]) (by positivity)
    _ = _ := by field_simp
  rw [affine_residual_second_derivative hx0 hy0]
  change -q * S + 2 * s * v - s ^ 2 / (x + y) ^ 2 ≤ _
  have hquad : 0 ≤ s ^ 2 / (x + y) ^ 2 := by positivity
  rw [show 2 / (27 * x ^ 4) = 2 * (1 / (27 * x ^ 4)) by ring] at hfixed
  linarith only [hfixed, hcross, hquad, neg_mul q S]

end D5.S3.Arith.Robin.PriceRecord.ModeThreeAffineResidualCurvature
