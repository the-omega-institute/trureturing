/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume
   mirror-E: none(waiver:edge-adapted-Lorentz-volume)
   anchors: []
   utility: none
   digest: The actual Cartesian hyperboloid edge chart has unit native volume density, through the axis and across rotations. -/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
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
private theorem scale_pos (x y : ℝ) : 0 < scale x y := by
  unfold scale
  positivity

private theorem scale_sq (x y : ℝ) : scale x y ^ 2 = 1+x^2+y^2 := by
  unfold scale
  exact Real.sq_sqrt (by positivity)

def point (z x y : ℝ) : LorentzPoint :=
  ⟨scale x y*cosh z, scale x y*sinh z, x,y⟩

/-- The chart is on the actual future unit sheet, including at x=y=0. -/
private theorem point_future_unit (z x y : ℝ) :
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

private theorem affine_deriv (t v : ℝ) :
    HasDerivAt (fun e : ℝ => t+e*v) v 0 := by
  convert ((hasDerivAt_id (0:ℝ)).mul_const v).const_add t using 1 <;> simp

/-- The displayed velocity arises from differentiating the actual hyperboloid
parameterization along every straight coordinate line. -/
private theorem actual_time_axial_derivatives (z x y dz dx dy : ℝ) :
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
  have hC := (Real.hasDerivAt_cosh (z+0*dz)).comp 0 (affine_deriv z dz)
  have hS := (Real.hasDerivAt_sinh (z+0*dz)).comp 0 (affine_deriv z dz)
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
private theorem actual_velocity_pairing (z x y dz dx dy ez ex ey : ℝ) :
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

/-- This is the quotient-rule normal block of the actual Klein map,
with the normal coordinates entering the time coordinate as well. -/
private theorem klein_normal_block_det (z x y : ℝ) :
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
private theorem klein_reciprocal_density (z x y : ℝ) :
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

open scoped Matrix

/-- Klein coordinates of the actual chart in axial, first normal, second normal order. -/
def klein (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let p := point (u 0) (u 1) (u 2)
  fun i => ![p.s, p.x, p.y] i / p.t

private theorem klein_differentiableAt (u : Fin 3 → ℝ) : DifferentiableAt ℝ klein u := by
  have hs : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => 1 + w 1 ^ 2 + w 2 ^ 2) u := by fun_prop
  have ha : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => scale (w 1) (w 2)) u :=
    hs.sqrt (by positivity)
  have ht : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => (point (w 0) (w 1) (w 2)).t) u := by
    exact ha.mul (Real.differentiable_cosh.differentiableAt.comp u (by fun_prop))
  have ht0 := (point_future_unit (u 0) (u 1) (u 2)).1.ne'
  let den : (Fin 3 → ℝ) → ℝ := fun w => (point (w 0) (w 1) (w 2)).t
  have hi : DifferentiableAt ℝ den⁻¹ u := ht.inv ht0
  have quotient (f : (Fin 3 → ℝ) → ℝ) (hf : DifferentiableAt ℝ f u) :
      DifferentiableAt ℝ (fun w => f w / den w) u := by
    rw [show (fun w => f w / den w) = f * den⁻¹ by
      funext w
      exact div_eq_mul_inv _ _]
    exact hf.mul hi
  apply differentiableAt_pi.2
  intro i
  fin_cases i
  · have hv : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => (point (w 0) (w 1) (w 2)).s) u :=
      ha.mul (Real.differentiable_sinh.differentiableAt.comp u (by fun_prop))
    exact quotient _ hv
  · have hx : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 1) u := by fun_prop
    exact quotient _ hx
  · have hy : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 2) u := by fun_prop
    exact quotient _ hy

private theorem projected_direction (z x y dz dx dy : ℝ) :
    let p := point z x y
    let v := velocity z x y dz dx dy
    let c := ![z, x, y]
    let d := ![dz, dx, dy]
    fderiv ℝ klein c d =
      ![(v.s*p.t-p.s*v.t)/p.t^2, (v.x*p.t-p.x*v.t)/p.t^2,
        (v.y*p.t-p.y*v.t)/p.t^2] := by
  intro p v c d
  have hpath : HasDerivAt (fun t : ℝ => c+t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add c
  have hchart : HasFDerivAt klein (fderiv ℝ klein c) ((fun t : ℝ => c+t • d) 0) := by
    simpa using (klein_differentiableAt c).hasFDerivAt
  have h := hchart.comp_hasDerivAt 0 hpath
  obtain ⟨ht, hs⟩ := actual_time_axial_derivatives z x y dz dx dy
  have hne : (point (z+0*dz) (x+0*dx) (y+0*dy)).t ≠ 0 := by
    simpa using (point_future_unit z x y).1.ne'
  funext i
  let read : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hc := read.hasFDerivAt.comp_hasDerivAt 0 h
  have hread : HasDerivAt (fun t : ℝ => klein (c+t • d) i) ((fderiv ℝ klein c d) i) 0 := hc
  fin_cases i
  · apply hread.unique
    simpa [klein, c, d, p, v] using hs.fun_div ht hne
  · apply hread.unique
    simpa [klein, c, d, p, v, point, velocity] using (affine_deriv x dx).fun_div ht hne
  · apply hread.unique
    simpa [klein, c, d, p, v, point, velocity] using (affine_deriv y dy).fun_div ht hne

/-- Columns of the actual Klein Fréchet derivative in the coordinate basis. -/
def kleinJacobian (z x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ klein ![z, x, y] (Pi.single j 1) i

/-- The determinant of the actual Klein derivative is the reciprocal
of the dimension-three hyperbolic density at the image point. -/
theorem klein_jacobian_density (z x y : ℝ) :
    let p := point z x y
    (kleinJacobian z x y).det = (1-((p.s/p.t)^2+(p.x/p.t)^2+(p.y/p.t)^2))^2 := by
  intro p
  let T := p.t
  let v := velocity z x y 0 1 0
  let w := velocity z x y 0 0 1
  have ha : scale x y ≠ 0 := (scale_pos x y).ne'
  have hc : cosh z ≠ 0 := (cosh_pos z).ne'
  have hr := cosh_sq_sub_sinh_sq z
  have j0 : fderiv ℝ klein ![z,x,y] (Pi.single (0 : Fin 3) 1) =
      ![1/cosh z^2, (-x*(velocity z x y 1 0 0).t)/T^2,
        (-y*(velocity z x y 1 0 0).t)/T^2] := by
    have h := projected_direction z x y 1 0 0
    have he : Pi.single (0 : Fin 3) (1 : ℝ) = ![1,0,0] := by
      ext i
      fin_cases i <;> simp
    rw [he]
    refine h.trans ?_
    ext i
    fin_cases i
    · dsimp [p, T]
      simp only [velocity, point, mul_zero, zero_add, zero_div, zero_mul, mul_one]
      field_simp [ha, hc]
      linear_combination hr
    · simp [p, T, point, velocity]
    · simp [p, T, point, velocity]
  have j1 : fderiv ℝ klein ![z,x,y] (Pi.single (1 : Fin 3) 1) =
      ![0, (T-x*v.t)/T^2, (-y*v.t)/T^2] := by
    have h := projected_direction z x y 0 1 0
    have he : Pi.single (1 : Fin 3) (1 : ℝ) = ![0,1,0] := by
      ext i
      fin_cases i <;> simp
    rw [he]
    refine h.trans ?_
    ext i
    fin_cases i
    · simp [point, velocity, ha, hc]
      ring
    · simp [p, T, v, point, velocity]
    · simp [p, T, v, point, velocity]
  have j2 : fderiv ℝ klein ![z,x,y] (Pi.single (2 : Fin 3) 1) =
      ![0, (-x*w.t)/T^2, (T-y*w.t)/T^2] := by
    have h := projected_direction z x y 0 0 1
    have he : Pi.single (2 : Fin 3) (1 : ℝ) = ![0,0,1] := by
      ext i
      fin_cases i <;> simp
    rw [he]
    refine h.trans ?_
    ext i
    fin_cases i
    · simp [point, velocity, ha, hc]
      ring
    · simp [p, T, w, point, velocity]
    · simp [p, T, w, point, velocity]
  rw [Matrix.det_fin_three]
  simp only [kleinJacobian, j0, j1, j2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, zero_mul, add_zero, sub_zero]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    Matrix.cons_val_zero]
  have hfactor :
      1 / cosh z ^ 2 * ((T-x*v.t)/T^2) * ((T-y*w.t)/T^2) -
        1 / cosh z ^ 2 * ((-x*w.t)/T^2) * ((-y*v.t)/T^2) =
      (1/cosh z^2)*(((T-x*v.t)/T^2)*((T-y*w.t)/T^2)-
        ((-x*w.t)/T^2)*((-y*v.t)/T^2)) := by ring
  rw [hfactor]
  change (1/cosh z^2)*(((T-x*v.t)/T^2)*((T-y*w.t)/T^2)-
      ((-x*w.t)/T^2)*((-y*v.t)/T^2)) = _
  rw [klein_normal_block_det]
  rw [← klein_reciprocal_density z x y]
  field_simp [ha, hc]

/-- Positive sheet points have a unique global Cartesian axial frame
parameter. This gives a closed-form inverse even on the edge. -/
private theorem actual_sheet_inverse (p : LorentzPoint) (ht : 0 < p.t)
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
private theorem actual_axis_readout (z x y : ℝ) :
    Real.log (((point z x y).t+(point z x y).s)/scale x y) = z := by
  have ha := (scale_pos x y).ne'
  change Real.log ((scale x y*cosh z+scale x y*sinh z)/scale x y) = z
  have he : cosh z+sinh z=exp z := by rw [Real.cosh_eq,Real.sinh_eq]; ring
  have h : (scale x y*cosh z+scale x y*sinh z)/scale x y=exp z := by
    rw [← he]; field_simp
  rw [h, Real.log_exp]

/-- Every point of the future unit sheet has exactly one axial parameter
with its actual two Cartesian normal coordinates. -/
theorem future_sheet_parameterization (p : LorentzPoint) (ht : 0 < p.t)
    (hp : lorentz p p = -1) :
    ∃! z : ℝ, point z p.x p.y = p := by
  refine ⟨Real.log ((p.t + p.s) / scale p.x p.y), actual_sheet_inverse p ht hp, ?_⟩
  intro z hz
  have h := actual_axis_readout z p.x p.y
  exact (hz ▸ h).symm

#print axioms future_sheet_parameterization
#print axioms actual_gram_det_one
#print axioms klein_jacobian_density

end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeVolume
