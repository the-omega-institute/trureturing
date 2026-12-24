/- GID: D5/S3/Quantum/Analysis/NullConeGravity/ScaledRadiationPressure
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/ScaledRadiationPressure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fixed-slope radiation pressure has a uniform reciprocal-scale bound. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

The fixed squared slope determines a rest variable through its constitutive equation.
The scaled pressure derivative has an exact cancellation which gives a bound uniform
over all squared slopes.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology

namespace D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure

/-- The squared slope and a supplied constitutive rest-variable branch. -/
structure Branch where
  slopeSq : ℝ
  rest : ℝ → ℝ

/-- Radiation pressure at a fixed slope, divided by the positive scale. -/
noncomputable def pressure (p : Branch) (x : ℝ) : ℝ :=
  (12 * p.rest x - 3 / (p.rest x)^2) / x

private theorem rest_derivative (p : Branch)
    (hrest : ∀ x > 0, 1 ≤ p.rest x ∧ (p.rest x)^2 - (p.rest x)⁻¹ = x^2 * p.slopeSq)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt p.rest (2 * x * p.slopeSq / (2 * p.rest x + ((p.rest x)^2)⁻¹)) x := by
  let denom := fun y => p.rest y + p.rest x + (p.rest y * p.rest x)⁻¹
  have hpos (y : ℝ) (hy : 0 < y) : 0 < p.rest y := zero_lt_one.trans_le (hrest y hy).1
  have hd (y : ℝ) (hy : 0 < y) : 2 ≤ denom y := by
    unfold denom
    linarith [(hrest x hx).1, (hrest y hy).1,
      inv_nonneg.mpr (mul_nonneg (hpos y hy).le (hpos x hx).le)]
  have hfactor (y : ℝ) (hy : 0 < y) :
      (p.rest y - p.rest x) * denom y = (y-x) * ((y+x)*p.slopeSq) := by
    calc
      _ = ((p.rest y)^2 - (p.rest y)⁻¹) - ((p.rest x)^2 - (p.rest x)⁻¹) := by
        dsimp [denom]
        field_simp [(hpos x hx).ne', (hpos y hy).ne']
        ring
      _ = _ := by rw [(hrest x hx).2, (hrest y hy).2]; ring
  have hquot (y : ℝ) (hy : 0 < y) :
      p.rest y - p.rest x = (y-x) * ((y+x)*p.slopeSq) / denom y :=
    (eq_div_iff (show denom y ≠ 0 from (show 0 < denom y by linarith [hd y hy]).ne')).mpr
      (hfactor y hy)
  have hcont : ContinuousAt p.rest x := by
    rw [Metric.continuousAt_iff]
    intro e he
    let C := |p.slopeSq| * (2 * x + 1) + 1
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨min (x / 2) (min 1 (e / C)), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hyx := abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))
    have hy0 : 0 < y := by linarith
    have hy1 := abs_lt.mp (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _)))
    have heC := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
    have hdy : 0 < denom y := by linarith [hd y hy0]
    rw [hquot y hy0, abs_div, abs_of_pos hdy, abs_mul, abs_mul,
      abs_of_pos (add_pos hy0 hx)]
    apply (div_lt_iff₀ hdy).mpr
    have hscale : (y + x) * |p.slopeSq| ≤ C := by
      have h := mul_le_mul_of_nonneg_right (show y + x ≤ 2*x+1 by linarith) (abs_nonneg p.slopeSq)
      dsimp [C]
      nlinarith
    calc
      _ = |y-x| * ((y+x)*|p.slopeSq|) := by ring
      _ ≤ |y-x| * C := mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
      _ < e := (lt_div_iff₀ hC).mp heC
      _ ≤ e * denom y := by nlinarith [mul_nonneg he.le (show 0 ≤ denom y - 1 by linarith [hd y hy0])]
  have hden : ContinuousAt denom x :=
    (hcont.add continuousAt_const).add ((hcont.mul continuousAt_const).inv₀ (mul_ne_zero
      (hpos x hx).ne' (hpos x hx).ne'))
  have hlim : Tendsto (fun y => ((y+x)*p.slopeSq) / denom y) (𝓝[≠] x)
      (𝓝 ((x+x)*p.slopeSq / denom x)) := by
    exact (((continuousAt_id.add continuousAt_const).mul continuousAt_const).div hden
      (show denom x ≠ 0 from (show 0 < denom x by linarith [hd x hx]).ne')).continuousWithinAt
  have heq : slope p.rest x =ᶠ[𝓝[≠] x] (fun y => ((y+x)*p.slopeSq) / denom y) := by
    have hnear : ∀ᶠ y in 𝓝[≠] x, 0 < y := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)
    filter_upwards [hnear, self_mem_nhdsWithin] with y hy hne
    have hyx : y ≠ x := hne
    have hdy : denom y ≠ 0 := (show 0 < denom y by linarith [hd y hy]).ne'
    rw [slope_def_field, hquot y hy]
    field_simp [sub_ne_zero.mpr hyx, hdy]
  apply hasDerivAt_iff_tendsto_slope.mpr
  simpa only [show x+x=2*x by ring, denom, pow_two, show p.rest x+p.rest x=2*p.rest x by ring]
    using hlim.congr' heq.symm

private theorem pressure_derivative (p : Branch)
    (hrest : ∀ x > 0, 1 ≤ p.rest x ∧ (p.rest x)^2 - (p.rest x)⁻¹ = x^2 * p.slopeSq)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pressure p) (-9 / (x^2 * (p.rest x)^2)) x := by
  let r := p.rest x
  have hr : 0 < r := zero_lt_one.trans_le (hrest x hx).1
  have hden : 0 < 2*r + (r^2)⁻¹ := by positivity
  have h := rest_derivative p hrest hx
  have hnum := (h.const_mul 12).sub (((h.pow 2).inv (pow_ne_zero _ hr.ne')).const_mul 3)
  have hdiv := hnum.div (hasDerivAt_id x) hx.ne'
  have hrule : p.slopeSq = (r^2 - r⁻¹)/x^2 := by
    apply (eq_div_iff (pow_ne_zero _ hx.ne')).mpr
    rw [mul_comm]
    exact (hrest x hx).2.symm
  convert hdiv using 1
  · funext y
    simp [pressure, div_eq_mul_inv]
  · norm_num only [Nat.reduceSub, pow_one, Nat.cast_two]
    change -9 / (x^2*r^2) =
      ((12 * (2*x*p.slopeSq / (2*r+(r^2)⁻¹)) -
        3 * (-(2*r * (2*x*p.slopeSq / (2*r+(r^2)⁻¹))) / (r^2)^2)) * x -
        (12*r-3*(r^2)⁻¹) * 1) / x^2
    rw [hrule]
    field_simp [hx.ne', hr.ne', hden.ne']
    ring

/-- Derivative and sharp slope-independent difference bound in the reciprocal scale. -/
theorem derivative_and_reciprocal_bound (p : Branch) :
    let observe := pressure p
    0 ≤ p.slopeSq →
    (∀ x > 0, 1 ≤ p.rest x ∧ (p.rest x)^2 - (p.rest x)⁻¹ = x^2 * p.slopeSq) →
    (∀ x > 0, HasDerivAt observe (-9 / (x^2 * (p.rest x)^2)) x) ∧
    ∀ x y, 0 < x → 0 < y → |observe y - observe x| ≤ 9 * |y⁻¹ - x⁻¹| := by
  intro observe _ hrest
  refine ⟨fun x => pressure_derivative p hrest, fun x y hx hy => ?_⟩
  let g := fun u : ℝ => observe u⁻¹
  have hg (u : ℝ) (hu : 0 < u) : HasDerivAt g (9 / (p.rest u⁻¹)^2) u := by
    have h := (pressure_derivative p hrest (inv_pos.mpr hu)).comp u
      ((hasDerivAt_id u).inv hu.ne')
    change HasDerivAt (pressure p ∘ Inv.inv) _ u
    convert h using 1
    change 9 / (p.rest u⁻¹)^2 =
      (-9 / ((u⁻¹)^2 * (p.rest u⁻¹)^2)) * (-1 / u^2)
    have hp : p.rest u⁻¹ ≠ 0 := (zero_lt_one.trans_le (hrest _ (inv_pos.mpr hu)).1).ne'
    field_simp [hu.ne', hp]
  have hbound (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : ‖deriv g u‖ ≤ (9 : ℝ) := by
    have hp := (hrest _ (inv_pos.mpr hu)).1
    have hp2 : 1 ≤ (p.rest u⁻¹)^2 := by nlinarith
    rw [(hg u hu).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (show 0 < (p.rest u⁻¹)^2 by positivity)).mpr (by linarith)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u (hu : u ∈ Ioi (0 : ℝ)) => (hg u hu).differentiableAt)
    hbound (convex_Ioi 0 : Convex ℝ (Ioi (0 : ℝ)))
    (show x⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hx)
    (show y⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hy)
  simpa only [g, inv_inv, Real.norm_eq_abs] using hh

end D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure
