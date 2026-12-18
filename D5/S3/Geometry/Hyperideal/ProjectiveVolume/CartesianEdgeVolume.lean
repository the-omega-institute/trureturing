/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume
   mirror-E: none(waiver:edge-adapted-Lorentz-volume)
   anchors: []
   utility: none
   digest: The actual Cartesian hyperboloid edge chart has unit native volume density, through the axis and across rotations. -/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeVolume
open Real
noncomputable section

structure LorentzPoint where
  t : ℝ
  s : ℝ
  x : ℝ
  y : ℝ

def lorentz (p q : LorentzPoint) : ℝ :=
  -p.t*q.t+p.s*q.s+p.x*q.x+p.y*q.y

def scale (x y : ℝ) := √(1+x^2+y^2)
theorem scale_pos (x y : ℝ) : 0 < scale x y := by
  unfold scale
  positivity

theorem scale_sq (x y : ℝ) : scale x y ^ 2 = 1+x^2+y^2 := by
  unfold scale
  exact Real.sq_sqrt (by positivity)

def point (z x y : ℝ) : LorentzPoint :=
  ⟨scale x y*cosh z, scale x y*sinh z, x,y⟩

/-- The chart is on the actual future unit sheet, including at x=y=0. -/
theorem point_future_unit (z x y : ℝ) :
    0 < (point z x y).t ∧ lorentz (point z x y) (point z x y) = -1 := by
  constructor
  · exact mul_pos (scale_pos x y) (cosh_pos z)
  · change -(scale x y*cosh z)*(scale x y*cosh z) +
        (scale x y*sinh z)*(scale x y*sinh z)+x*x+y*y = -1
    have h := cosh_sq_sub_sinh_sq z
    linear_combination -(scale x y)^2*h - scale_sq x y

def velocity (z x y dz dx dy : ℝ) : LorentzPoint :=
  let a := scale x y
  let da := (x*dx+y*dy)/a
  ⟨da*cosh z+a*sinh z*dz, da*sinh z+a*cosh z*dz, dx,dy⟩

private theorem cosh_deriv (z : ℝ) : HasDerivAt cosh (sinh z) z := by
  have h₁ := Real.hasDerivAt_exp z
  have h₂ := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
  have h := (h₁.add h₂).div_const 2
  convert h using 1
  · funext t; exact Real.cosh_eq t
  · simp [Real.sinh_eq, sub_eq_add_neg]

private theorem sinh_deriv (z : ℝ) : HasDerivAt sinh (cosh z) z := by
  have h₁ := Real.hasDerivAt_exp z
  have h₂ := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
  have h := (h₁.sub h₂).div_const 2
  convert h using 1
  · funext t; exact Real.sinh_eq t
  · simp [Real.cosh_eq]

private theorem affine_deriv (t v : ℝ) :
    HasDerivAt (fun e : ℝ => t+e*v) v 0 := by
  convert ((hasDerivAt_id (0:ℝ)).mul_const v).const_add t using 1 <;> simp

/-- The displayed velocity arises from differentiating the actual hyperboloid
parameterization along every straight coordinate line. -/
theorem actual_time_axial_derivatives (z x y dz dx dy : ℝ) :
    HasDerivAt (fun e : ℝ => (point (z+e*dz) (x+e*dx) (y+e*dy)).t)
      (velocity z x y dz dx dy).t 0 ∧
    HasDerivAt (fun e : ℝ => (point (z+e*dz) (x+e*dx) (y+e*dy)).s)
      (velocity z x y dz dx dy).s 0 := by
  have hx := (affine_deriv x dx).pow 2
  have hy := (affine_deriv y dy).pow 2
  have hq : HasDerivAt (fun e : ℝ => 1+(x+e*dx)^2+(y+e*dy)^2)
      (2*x*dx+2*y*dy) 0 := by
    convert (hx.const_add 1).add hy using 1
    simp
  have hnon : 1+(x+0*dx)^2 + (y+0*dy)^2 ≠ 0 := by positivity
  have ha := hq.sqrt hnon
  have hA : HasDerivAt (fun e : ℝ => scale (x+e*dx) (y+e*dy))
      ((x*dx+y*dy)/scale x y) 0 := by
    simp only [zero_mul,add_zero] at ha
    convert ha using 1
    · rfl
    · change (x*dx+y*dy)/scale x y = (2*x*dx+2*y*dy)/(2*scale x y)
      ring
  have hC := (cosh_deriv (z+0*dz)).comp 0 (affine_deriv z dz)
  have hS := (sinh_deriv (z+0*dz)).comp 0 (affine_deriv z dz)
  constructor
  · convert hA.mul hC using 1
    · rfl
    · simp only [velocity, Function.comp_apply, zero_mul, add_zero]
      ring
  · convert hA.mul hS using 1
    · rfl
    · simp only [velocity, Function.comp_apply, zero_mul, add_zero]
      ring

/-- The velocity metric is regular at the axis. The sign of the axial
coordinate is from the future sheet and not a projective convention. -/
theorem actual_velocity_pairing (z x y dz dx dy ez ex ey : ℝ) :
    lorentz (velocity z x y dz dx dy) (velocity z x y ez ex ey) =
      scale x y ^ 2 * dz*ez + dx*ex+dy*ey -
        ((x*dx+y*dy)/scale x y)*((x*ex+y*ey)/scale x y) := by
  dsimp only [lorentz, velocity]
  linear_combination
    ((scale x y)^2*dz*ez-((x*dx+y*dy)/scale x y)*((x*ex+y*ey)/scale x y)) *
      cosh_sq_sub_sinh_sq z

/-- Gram determinant from the true tangent columns, in axis/normal/normal order.
The axial-normal entries vanish. No zero Jacobian occurs at the axis. -/
theorem actual_gram_det_one (z x y : ℝ) :
    let u := velocity z x y 1 0 0
    let v := velocity z x y 0 1 0
    let w := velocity z x y 0 0 1
    lorentz u v = 0 ∧ lorentz u w = 0 ∧
    lorentz u u * (lorentz v v * lorentz w w - lorentz v w ^ 2) = 1 := by
  simp only [actual_velocity_pairing]
  norm_num
  have ha := (scale_pos x y).ne'
  calc
    _ = scale x y ^ 2 - x^2-y^2 := by field_simp; ring
    _ = 1 := by linarith [scale_sq x y]

def polar (b : ℝ) : LorentzPoint := ⟨sinh b, cosh b,0,0⟩

/-- Right polar planes are ordinary axial coordinate planes with no angular
or radial dependence. The reversed inward normal gives the upper endpoint. -/
theorem actual_polar_pairing (z x y b : ℝ) :
    lorentz (point z x y) (polar b) = scale x y * sinh (z-b) := by
  simp only [lorentz,point,polar,sinh_sub]
  ring

/-- This is the quotient-rule normal block of the actual Klein map,
with the normal coordinates entering the time coordinate as well. -/
theorem klein_normal_block_det (z x y : ℝ) :
    let T := (point z x y).t
    let v := velocity z x y 0 1 0
    let w := velocity z x y 0 0 1
    ((T-x*v.t)/T^2)*((T-y*w.t)/T^2) -
      ((-x*w.t)/T^2)*((-y*v.t)/T^2) =
      1/(scale x y ^ 4 * cosh z ^ 2) := by
  have ha := (scale_pos x y).ne'
  have hc := (cosh_pos z).ne'
  dsimp only [point,velocity]
  field_simp
  linear_combination cosh z ^ 2 * scale x y ^ 2 * scale_sq x y

/-- The projective model has the same unit volume density. The axial quotient
is sinh(z)/cosh(z), so its two normal derivatives vanish and its axial
derivative equals 1/cosh(z)^2. The full determinant is this times the normal
block, the reciprocal of the standard projective density. -/
theorem klein_reciprocal_density (z x y : ℝ) :
    let p := point z x y
    1/(scale x y ^ 4 * cosh z ^ 4) =
      (1-((p.s/p.t)^2+(p.x/p.t)^2+(p.y/p.t)^2))^2 := by
  have ht := (point_future_unit z x y).1.ne'
  have hp := (point_future_unit z x y).2
  let p := point z x y
  have ht' : p.t ≠ 0 := ht
  have h : 1-((p.s/p.t)^2+(p.x/p.t)^2+(p.y/p.t)^2) = 1/p.t^2 := by
    field_simp
    unfold lorentz at hp
    nlinarith only [hp]
  change 1/(scale x y ^ 4 * cosh z ^ 4) =
    (1-((p.s/p.t)^2+(p.x/p.t)^2+(p.y/p.t)^2))^2
  rw [h]
  dsimp only [p,point]
  ring

#print axioms klein_normal_block_det
#print axioms klein_reciprocal_density

/-- Positive sheet points have a unique global Cartesian axial frame
parameter. This gives a closed-form inverse even on the edge. -/
theorem actual_sheet_inverse (p : LorentzPoint) (ht : 0 < p.t)
    (hp : lorentz p p = -1) :
    point (Real.log ((p.t+p.s)/scale p.x p.y)) p.x p.y = p := by
  let a := scale p.x p.y
  let u := (p.t+p.s)/a
  have ha : 0 < a := scale_pos _ _
  have hq : p.t^2-p.s^2 = a^2 := by
    unfold lorentz at hp
    have h := scale_sq p.x p.y
    dsimp [a]
    nlinarith only [hp,h]
  have hsum : 0 < p.t+p.s := by
    by_contra! hn
    have hm : 0 ≤ (-(p.t+p.s))*(p.t-p.s) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hm,hq,sq_pos_of_pos ha]
  have hu : 0 < u := div_pos hsum ha
  have hey : exp (log u) = u := exp_log hu
  have heyn : exp (-log u) = (p.t-p.s)/a := by
    rw [Real.exp_neg, hey]
    dsimp [u]
    field_simp
    nlinarith only [hq]
  cases p with
  | mk t s x y =>
    change LorentzPoint.mk (a*cosh (log u)) (a*sinh (log u)) x y = _
    congr 1
    · rw [Real.cosh_eq, hey, heyn]
      dsimp [u]; field_simp; ring
    · rw [Real.sinh_eq, hey, heyn]
      dsimp [u]; field_simp; ring

/-- The inverse reads the literal axial coordinate even at zero radius. -/
theorem actual_axis_readout (z x y : ℝ) :
    Real.log (((point z x y).t+(point z x y).s)/scale x y) = z := by
  have ha := (scale_pos x y).ne'
  change Real.log ((scale x y*cosh z+scale x y*sinh z)/scale x y) = z
  have he : cosh z+sinh z=exp z := by rw [Real.cosh_eq,Real.sinh_eq]; ring
  have h : (scale x y*cosh z+scale x y*sinh z)/scale x y=exp z := by
    rw [← he]; field_simp
  rw [h, Real.log_exp]

/-- Literal rotation of the physical normal slice commutes with development;
no axial-dependent Jacobian adjustment is needed on a matched seam. -/
theorem normal_rotation_point (z x y c s : ℝ) (h : c^2+s^2=1) :
    point z (c*x-s*y) (s*x+c*y) =
      ⟨(point z x y).t, (point z x y).s, c*x-s*y, s*x+c*y⟩ := by
  have he : 1+(c*x-s*y)^2+(s*x+c*y)^2 = 1+x^2+y^2 := by
    linear_combination (x^2+y^2)*h
  have ha : scale (c*x-s*y) (s*x+c*y) = scale x y := by
    simp only [scale,he]
  simp only [point,ha]

#print axioms actual_axis_readout
#print axioms normal_rotation_point
#print axioms actual_sheet_inverse
#print axioms point_future_unit
#print axioms actual_time_axial_derivatives
#print axioms actual_velocity_pairing
#print axioms actual_gram_det_one
#print axioms actual_polar_pairing

end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeVolume
