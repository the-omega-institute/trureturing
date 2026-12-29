/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPRadialBoundaryTarget
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPRadialBoundaryTarget
   mirror-E: none(waiver:exact-geometric-certificate)
   anchors: []
   utility: none
   digest: Exact scoped geometric target and determinant certificate. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Tactic
noncomputable section
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPRadialBoundaryTarget

/-- Edge order: 12, 13, 14, 34, 24, 23. -/
abbrev gram := OriginalCosineDeterminantInterface.gram

def delta (a b c d e f : ℝ) : ℝ := -(gram a b c d e f).det

private def triangleT (a b c d e f : ℝ) : ℝ :=
  a*b*f + a*c*e + b*c*d + d*e*f

private def c1 (a b c d e f : ℝ) : ℝ := 8*((a+d)+(b+e)+(c+f))
private def c2 (a b c d e f : ℝ) : ℝ :=
  4*((a+d)*(b+e)+(a+d)*(c+f)+(b+e)*(c+f))
private def c3 (a b c d e f : ℝ) : ℝ :=
  2*(triangleT a b c d e f + (a+d)*(b*e+c*f-a*d) +
     (b+e)*(a*d+c*f-b*e) + (c+f)*(a*d+b*e-c*f))
private def c4 (a b c d e f : ℝ) : ℝ :=
  2*((a*d)*(b*e)+(a*d)*(c*f)+(b*e)*(c*f)) -
    ((a*d)^2+(b*e)^2+(c*f)^2)

private theorem radial_expansion (a b c d e f s : ℝ) :
    delta (1+s*a) (1+s*b) (1+s*c) (1+s*d) (1+s*e) (1+s*f) =
      16 + c1 a b c d e f*s + c2 a b c d e f*s^2 +
        c3 a b c d e f*s^3 + c4 a b c d e f*s^4 := by
  simp [delta, gram, OriginalCosineDeterminantInterface.gram, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.succAbove]
  unfold c1 c2 c3 c4 triangleT
  ring

private theorem c3_swapAB (a b c d e f : ℝ) :
    c3 b a c e d f = c3 a b c d e f := by
  unfold c3 triangleT
  ring

private theorem c3_swapAC (a b c d e f : ℝ) :
    c3 c b a f e d = c3 a b c d e f := by
  unfold c3 triangleT
  ring

private theorem c4_swapAB (a b c d e f : ℝ) :
    c4 b a c e d f = c4 a b c d e f := by
  unfold c4
  ring

private theorem c4_swapAC (a b c d e f : ℝ) :
    c4 c b a f e d = c4 a b c d e f := by
  unfold c4
  ring

private theorem twice_sqrt_product_le_add (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*Real.sqrt (u*v) ≤ u+v := by
  calc
    2*Real.sqrt (u*v) = 2*Real.sqrt u*Real.sqrt v := by
      rw [Real.sqrt_mul hu]
      ring
    _ ≤ (Real.sqrt u)^2+(Real.sqrt v)^2 := two_mul_le_add_sq _ _
    _ = u+v := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- The maximal opposite-pair case; no cubic-sign premise is supplied. -/
private theorem c3_nonneg_maxA (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hAB : b*e ≤ a*d) (hAC : c*f ≤ a*d)
    (h4 : 0 ≤ c4 a b c d e f) : 0 ≤ c3 a b c d e f := by
  let r := Real.sqrt ((b*e)*(c*f))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = (b*e)*(c*f) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hb he) (mul_nonneg hc hf))
  have hbfce := twice_sqrt_product_le_add (b*f) (c*e)
    (mul_nonneg hb hf) (mul_nonneg hc he)
  have hbcef := twice_sqrt_product_le_add (b*c) (e*f)
    (mul_nonneg hb hc) (mul_nonneg he hf)
  have hprod1 : (b*f)*(c*e) = (b*e)*(c*f) := by ring
  have hprod2 : (b*c)*(e*f) = (b*e)*(c*f) := by ring
  rw [hprod1] at hbfce
  rw [hprod2] at hbcef
  have ht1 := mul_le_mul_of_nonneg_left hbfce ha
  have ht2 := mul_le_mul_of_nonneg_left hbcef hd
  have ht : 2*(a+d)*r ≤ triangleT a b c d e f := by
    dsimp [r]
    unfold triangleT
    nlinarith only [ht1, ht2]
  have hdisc : (a*d-b*e-c*f)^2 ≤ 4*((b*e)*(c*f)) := by
    unfold c4 at h4
    nlinarith only [h4]
  have hupper : a*d-b*e-c*f ≤ 2*r := by
    have h := Real.le_sqrt_of_sq_le hdisc
    have heq : Real.sqrt (4*((b*e)*(c*f))) = 2*r := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      nlinarith only [hr2]
    rwa [heq] at h
  have hgap : 0 ≤ b*e+c*f-a*d+2*r := by linarith
  have hp := mul_nonneg (add_nonneg ha hd) hgap
  have hq := mul_nonneg (add_nonneg hb he)
    (show 0 ≤ a*d+c*f-b*e by nlinarith [mul_nonneg hc hf])
  have hrr := mul_nonneg (add_nonneg hc hf)
    (show 0 ≤ a*d+b*e-c*f by nlinarith [mul_nonneg hb he])
  unfold c3
  nlinarith only [ht, hp, hq, hrr]

/-- Cubic positivity is derived from the quartic sign for the same six coordinates. -/
private theorem cubic_nonneg_of_quartic_nonneg (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h4 : 0 ≤ c4 a b c d e f) : 0 ≤ c3 a b c d e f := by
  by_cases hAB : b*e ≤ a*d
  · by_cases hAC : c*f ≤ a*d
    · exact c3_nonneg_maxA a b c d e f ha hb hc hd he hf hAB hAC h4
    · have hCA : a*d ≤ c*f := (lt_of_not_ge hAC).le
      have hCB : b*e ≤ c*f := hAB.trans hCA
      have h4' : 0 ≤ c4 c b a f e d := by rwa [c4_swapAC]
      have h := c3_nonneg_maxA c b a f e d hc hb ha hf he hd hCB hCA h4'
      rwa [c3_swapAC] at h
  · have hBA : a*d ≤ b*e := (lt_of_not_ge hAB).le
    by_cases hBC : c*f ≤ b*e
    · have h4' : 0 ≤ c4 b a c e d f := by rwa [c4_swapAB]
      have h := c3_nonneg_maxA b a c e d f hb ha hc he hd hf hBA hBC h4'
      rwa [c3_swapAB] at h
    · have hCB : b*e ≤ c*f := (lt_of_not_ge hBC).le
      have hCA : a*d ≤ c*f := hBA.trans hCB
      have h4' : 0 ≤ c4 c b a f e d := by rwa [c4_swapAC]
      have h := c3_nonneg_maxA c b a f e d hc hb ha hf he hd hCB hCA h4'
      rwa [c3_swapAC] at h

/-- Strict radial lower bound up to the actual closed Gram boundary.
   The coefficient sign proof is reused from GramDomainContraction
   (protected blob 556c9e05214b097c2165c6d36eac20d87f5e9d19); the stronger
   interpolating bound exposes the quantitative boundary gap. -/
theorem radial_strong_bound (a b c d e f s : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    16*(1-s^3)+s^3*min 16 (delta a b c d e f) ≤
      delta (1+s*(a-1)) (1+s*(b-1)) (1+s*(c-1))
        (1+s*(d-1)) (1+s*(e-1)) (1+s*(f-1)) := by
  have ha0 : 0 ≤ a-1 := sub_nonneg.mpr ha
  have hb0 : 0 ≤ b-1 := sub_nonneg.mpr hb
  have hc0 : 0 ≤ c-1 := sub_nonneg.mpr hc
  have hd0 : 0 ≤ d-1 := sub_nonneg.mpr hd
  have he0 : 0 ≤ e-1 := sub_nonneg.mpr he
  have hf0 : 0 ≤ f-1 := sub_nonneg.mpr hf
  let A := c1 (a-1) (b-1) (c-1) (d-1) (e-1) (f-1)
  let B := c2 (a-1) (b-1) (c-1) (d-1) (e-1) (f-1)
  let C := c3 (a-1) (b-1) (c-1) (d-1) (e-1) (f-1)
  let D := c4 (a-1) (b-1) (c-1) (d-1) (e-1) (f-1)
  have hA : 0 ≤ A := by dsimp [A, c1]; positivity
  have hB : 0 ≤ B := by dsimp [B, c2]; positivity
  have hexp := radial_expansion (a-1) (b-1) (c-1) (d-1) (e-1) (f-1) s
  change delta (1+s*(a-1)) (1+s*(b-1)) (1+s*(c-1))
      (1+s*(d-1)) (1+s*(e-1)) (1+s*(f-1)) =
        16+A*s+B*s^2+C*s^3+D*s^4 at hexp
  have hone : delta a b c d e f = 16+A+B+C+D := by
    simpa [A, B, C, D] using
      radial_expansion (a-1) (b-1) (c-1) (d-1) (e-1) (f-1) 1
  rw [hexp]
  by_cases hD : 0 ≤ D
  · have hC : 0 ≤ C := cubic_nonneg_of_quartic_nonneg
      (a-1) (b-1) (c-1) (d-1) (e-1) (f-1)
      (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
      (sub_nonneg.mpr hd) (sub_nonneg.mpr he) (sub_nonneg.mpr hf) hD
    have hsum : 0 ≤ A*s+B*s^2+C*s^3+D*s^4 :=
      add_nonneg
        (add_nonneg (add_nonneg (mul_nonneg hA hs0) (mul_nonneg hB (sq_nonneg s)))
          (mul_nonneg hC (pow_nonneg hs0 3)))
        (mul_nonneg hD (pow_nonneg hs0 4))
    have hle := mul_le_mul_of_nonneg_left (min_le_left 16 (delta a b c d e f)) (pow_nonneg hs0 3)
    linarith only [hsum,hle]
  · have hDn : D ≤ 0 := (lt_of_not_ge hD).le
    have hs3 : 0 ≤ s^3 := pow_nonneg hs0 _
    have hm : 0 ≤ 1-s := sub_nonneg.mpr hs1
    have ht0 : 0 ≤ 1-s^3 := by
      have hp := mul_nonneg hm (show 0 ≤ 1+s+s^2 by positivity)
      nlinarith only [hp]
    have ht1 : 0 ≤ s-s^3 := by
      have hp := mul_nonneg (mul_nonneg hs0 hm) (show 0 ≤ 1+s by positivity)
      nlinarith only [hp]
    have ht2 : 0 ≤ s^2-s^3 := by
      have hp := mul_nonneg (sq_nonneg s) hm
      nlinarith only [hp]
    have ht4 : s^4-s^3 ≤ 0 := by
      have hp := mul_nonpos_of_nonneg_of_nonpos hs3 (show s-1 ≤ 0 by linarith)
      nlinarith only [hp]
    have hprod1 := mul_nonneg hA ht1
    have hprod2 := mul_nonneg hB ht2
    have hprod4 := mul_nonneg_of_nonpos_of_nonpos hDn ht4
    have hcompare : 16*(1-s^3)+s^3*(delta a b c d e f) ≤
        16+A*s+B*s^2+C*s^3+D*s^4 := by
      rw [hone]
      nlinarith only [hprod1, hprod2, hprod4]
    have hm1 := mul_le_mul_of_nonneg_left (min_le_right 16 (delta a b c d e f)) hs3
    linarith only [hm1,hcompare]


/-- Every nonnegative original Gram defect acquires a uniform positive
gap under a strict radial shortening in cosh coordinates. -/
theorem radial_linear_gap (a b c d e f s : ℝ)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c)
    (hd : 1≤d) (he : 1≤e) (hf : 1≤f)
    (hs0 : 0≤s) (hs1 : s≤1) (hD : 0≤delta a b c d e f) :
    16*(1-s)≤delta (1+s*(a-1)) (1+s*(b-1)) (1+s*(c-1))
      (1+s*(d-1)) (1+s*(e-1)) (1+s*(f-1)) := by
  have hh := radial_strong_bound a b c d e f s ha hb hc hd he hf hs0 hs1
  have hx := mul_nonneg (pow_nonneg hs0 3) (le_min (by norm_num : (0:ℝ)≤16) hD)
  have hy := mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (show 0≤1+s by positivity)
  nlinarith only [hh,hx,hy]

theorem radial_boundary_strict (a b c d e f s : ℝ)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c)
    (hd : 1≤d) (he : 1≤e) (hf : 1≤f)
    (hs0 : 0≤s) (hs1 : s<1) (hD : 0≤delta a b c d e f) :
    0<delta (1+s*(a-1)) (1+s*(b-1)) (1+s*(c-1))
      (1+s*(d-1)) (1+s*(e-1)) (1+s*(f-1)) :=
  (show 0<16*(1-s) by linarith).trans_le
    (radial_linear_gap a b c d e f s ha hb hc hd he hf hs0 hs1.le hD)

#print axioms radial_strong_bound
#print axioms radial_linear_gap
#print axioms radial_boundary_strict
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPRadialBoundaryTarget
