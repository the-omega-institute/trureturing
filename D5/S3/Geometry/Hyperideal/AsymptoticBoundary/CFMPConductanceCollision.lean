/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPConductanceCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPConductanceCollision
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Exact parallel conductance, weighted face collision and capped mass identities. -/
import Mathlib.Tactic
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPConductanceCollision

/-- Homogeneous two-child conductance is the minimum of the voltage split cost. -/
theorem parallel_square_identity {R : Type*} [CommRing R] (x y t : R) :
    (x+y)*(x*t^2+y*(1-t)^2)-x*y=((x+y)*t-y)^2 := by ring

theorem parallel_voltage_lower (x y t : ℝ) (h : 0 < x+y) :
    x*y/(x+y) ≤ x*t^2+y*(1-t)^2 := by
  apply (div_le_iff₀ h).2
  have hs := sq_nonneg ((x+y)*t-y)
  rw [←parallel_square_identity] at hs
  linarith

theorem parallel_voltage_attained (x y : ℝ) (h : 0 < x+y) :
    x*y/(x+y) = x*(y/(x+y))^2+y*(1-y/(x+y))^2 := by
  field_simp
  ring

/-- Unit-cost ternary conductance completion of squares, with the three
normalized voltage drops summing to one. -/
theorem unit_conductance_square_identity {R : Type*} [CommRing R] (x y a b : R) :
    (x*y+x+y)^2*(x*a^2+y*b^2+(1-a-b)^2)-x*y*(x*y+x+y) =
      x*((x*y+x+y)*a-y)^2+y*((x*y+x+y)*b-x)^2+
        ((x*y+x+y)*(1-a-b)-x*y)^2 := by ring

theorem unit_conductance_lower (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x*y/(x*y+x+y) ≤ x*a^2+y*b^2+(1-a-b)^2 := by
  have hd : 0 < x*y+x+y := by positivity
  apply (div_le_iff₀ hd).2
  have hs : 0 ≤ x*((x*y+x+y)*a-y)^2+y*((x*y+x+y)*b-x)^2+
       ((x*y+x+y)*(1-a-b)-x*y)^2 := by positivity
  rw [←unit_conductance_square_identity] at hs
  by_contra! hn
  have hp := mul_lt_mul_of_pos_left hn hd
  nlinarith

theorem unit_conductance_attained (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x*y/(x*y+x+y) =
      x*(y/(x*y+x+y))^2+y*(x/(x*y+x+y))^2+
      (1-y/(x*y+x+y)-x/(x*y+x+y))^2 := by
  have hd : x*y+x+y ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- Normalized weighted face collision majorant. The three inputs are
eta_i times the corresponding normalized edge mass. -/
theorem weighted_face_identity {R : Type*} [CommRing R]
    (e1 e2 e3 x1 x2 x3 u12 u13 u23 : R) :
    (1+u12+u13)*(e1*x1)^2+(1+u12+u23)*(e2*x2)^2+
    (1+u13+u23)*(e3*x3)^2+
    (1+u12)*e1*e2*(x1^2+x2^2)+(1+u13)*e1*e3*(x1^2+x3^2)+
    (1+u23)*e2*e3*(x2^2+x3^2) -
    ((e1*x1+e2*x2+e3*x3)^2+
     u12*(e1*x1+e2*x2)^2+u13*(e1*x1+e3*x3)^2+u23*(e2*x2+e3*x3)^2) =
    (1+u12)*e1*e2*(x1-x2)^2+(1+u13)*e1*e3*(x1-x3)^2+
    (1+u23)*e2*e3*(x2-x3)^2 := by ring

theorem weighted_face_majorant (e1 e2 e3 x1 x2 x3 u12 u13 u23 : ℝ)
    (h1 : 0 ≤ e1) (h2 : 0 ≤ e2) (h3 : 0 ≤ e3)
    (h12 : 0 ≤ u12) (h13 : 0 ≤ u13) (h23 : 0 ≤ u23) :
    (e1*x1+e2*x2+e3*x3)^2+
     u12*(e1*x1+e2*x2)^2+u13*(e1*x1+e3*x3)^2+u23*(e2*x2+e3*x3)^2 ≤
    (1+u12+u13)*(e1*x1)^2+(1+u12+u23)*(e2*x2)^2+
    (1+u13+u23)*(e3*x3)^2+
    (1+u12)*e1*e2*(x1^2+x2^2)+(1+u13)*e1*e3*(x1^2+x3^2)+
    (1+u23)*e2*e3*(x2^2+x3^2) := by
  have h := weighted_face_identity e1 e2 e3 x1 x2 x3 u12 u13 u23
  have hn : 0 ≤ (1+u12)*e1*e2*(x1-x2)^2+(1+u13)*e1*e3*(x1-x3)^2+
    (1+u23)*e2*e3*(x2-x3)^2 := by positivity
  linarith

/-- Two old edge contributions at an apex child preserve the maximum mass cap. -/
theorem child_cap (m a b : ℝ) (ha : a ≤ m/2) (hb : b ≤ m/2) : a+b ≤ m := by linarith

/-- Three old edge contributions give the exact factor 3/2 at the shared apex. -/
theorem apex_cap (m a b c : ℝ) (ha : a ≤ m/2) (hb : b ≤ m/2)
    (hc : c ≤ m/2) : a+b+c ≤ 3*m/2 := by linarith

/-- Exact rational weighted-tail coefficient for the terminal mass 1/20 cap. -/
theorem weighted_tail_coefficient :
    (4:ℚ)*(1+(3/10)^2/(6*(1-(3/10)^2)))=370/91 := by norm_num

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPConductanceCollision
