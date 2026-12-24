/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspVolumeLimit
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CuspVolumeLimit
   mirror-E: none(waiver:uniform-cusp-tail-volume)
   anchors: []
   utility: none
   digest: Actual polar feasibility gives a uniform inverse-square integration bound and the exact canonical collar volume. -/
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspVolumeLimit

private theorem compact_margin (q e d : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1/8)
    (he : 0 ≤ e) (he' : e ≤ 1/6)
    (hd : |d| ≤ e/2 + (7/6)*q) :
    q+e/4 ≤ 2*q-3*q^2-d^2+(e/2)*((1-q)^2-d^2) := by
  have h1 : |d| ≤ 11/48 := by linarith
  have h2 : d^2 ≤ (11/48)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 11/48+|d| by positivity)
    rw [← sq_abs d]
    nlinarith only [h]
  have ha : 0 ≤ e/2+(7/6)*q := by positivity
  have h3 : d^2 ≤ (e/2+(7/6)*q)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hd) (add_nonneg ha (abs_nonneg d))
    rw [← sq_abs d]
    nlinarith only [h]
  have dsq : d^2 ≤ e^2/2 + (49/18)*q^2 := by
    nlinarith only [h3, sq_nonneg (e/2-(7/6)*q)]
  have eq : e^2/2 ≤ e/12 := by
    nlinarith only [mul_nonneg he (sub_nonneg.mpr he')]
  have qq : q^2 ≤ q/8 := by
    nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq')]
  have h4 : (7/8)^2 ≤ (1-q)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-q-7/8 by linarith)
      (show 0 ≤ 1-q+7/8 by linarith)]
  have h5 : 0 ≤ (e/2) * ((1-q)^2-d^2-((7/8)^2-(11/48)^2)) := by
    exact mul_nonneg (by positivity) (by nlinarith only [h2,h4])
  nlinarith only [dsq,eq,qq,h5,he,hq]

/-- Uniform bound on the literal quadratic near the ideal edge midpoint.
The crossed polar rows, not an independently assumed strip condition, force the width. -/
theorem physical_margin (x y z w e a b c d f : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : x+y+z+w=1) (hq : z+w≤1/8)
    (he : 0 ≤ e) (he' : e≤1/6)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) (hf : 1≤f)
    (ha' : a≤7/6) (hb' : b≤7/6) (hc' : c≤7/6) (hd' : d≤7/6)
    (hp : x - (1+e)*y - a*z - b*w ≤ 0)
    (hp' : y - (1+e)*x - c*z - d*w ≤ 0) :
    |x-y|≤e/2+(7/6)*(z+w) ∧
      z+w+e/4 ≤ -(x^2+y^2+z^2+w^2-2*((1+e)*x*y+a*x*z+b*x*w+c*y*z+d*y*w+f*z*w)) := by
  have hwidth : |x-y|≤e/2+(7/6)*(z+w) := by
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hy2 : y≤1/2 := by linarith
      nlinarith only [hp, mul_nonneg he (sub_nonneg.mpr hy2),
        mul_nonneg (sub_nonneg.mpr ha') hz, mul_nonneg (sub_nonneg.mpr hb') hw]
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      have hx2 : x≤1/2 := by linarith
      nlinarith only [hp', mul_nonneg he (sub_nonneg.mpr hx2),
        mul_nonneg (sub_nonneg.mpr hc') hz, mul_nonneg (sub_nonneg.mpr hd') hw]
  refine ⟨hwidth, ?_⟩
  have h0 := compact_margin (z+w) e (x-y) (add_nonneg hz hw) hq he he' hwidth
  have hp2 : (1-(z+w))^2-(x-y)^2 = 4*x*y := by
    rw [show 1-(z+w)=x+y by linarith]
    ring
  rw [hp2] at h0
  have hsQ : (z+w)*(x+y+z+w-1)=0 := by rw [hs,sub_self,mul_zero]
  have rem : 0 ≤ 2*((a-1)*x*z+(b-1)*x*w+(c-1)*y*z+(d-1)*y*w+(f-1)*z*w)+4*z*w := by
    positivity
  nlinarith only [h0, hsQ, rem]

/-- The Jacobian estimate reduces each transverse slice to a uniform bound,
even at angular parameters tending independently to zero. -/
theorem transverse_majorant (q e : ℝ) (hq : 0≤q) (he : 0≤e)
    (hpos : 0<q+e/4) :
    (q * (e + (7/3)*q) / 2) / (q+e/4)^2 ≤ 2 := by
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
  have h := mul_nonneg hq (show 0≤4*(q+e/4)-(e+(7/3)*q) by linarith)
  have k := mul_nonneg he (le_of_lt hpos)
  nlinarith only [h,k]

/-- Exact integral of the actual Fermi sector in its radial variable
s = sinh r; integrating the axial length and the angular width is separated. -/
private theorem collar_volume (theta ell S : ℝ) :
    (∫ s in (0:ℝ)..S, theta*ell*s) = theta*ell*S^2/2 := by
  have H (t : ℝ) : HasDerivAt (fun s : ℝ => theta*ell*(s*s)/2) (theta*ell*t) t := by
    have R := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (theta*ell/2)
    convert R using 1
    · funext z
      simp [id]
      ring
    · simp [id]
      ring
  have C : Continuous (fun s : ℝ => theta*ell*s) := continuous_const.mul continuous_id
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t) (C.intervalIntegrable 0 S)]
  ring

/-- The canonically cut sector consumes the physical radius relation
sinh(R)^2 (cosh(ell)^2 - 1) = 1. -/
theorem canonical_collar_volume (theta ell S h : ℝ) (hs : S^2*(h^2-1)=1) :
    (∫ s in (0:ℝ)..S, theta*ell*s) = theta*ell/(2*(h^2-1)) := by
  have h0 : h^2-1 ≠ 0 := by
    intro hn
    simp [hn] at hs
  rw [collar_volume]
  apply (eq_div_iff (mul_ne_zero (by norm_num) h0)).2
  calc
    _ = theta*ell*(S^2*(h^2-1)) := by ring
    _ = theta*ell := by rw [hs,mul_one]

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspVolumeLimit
