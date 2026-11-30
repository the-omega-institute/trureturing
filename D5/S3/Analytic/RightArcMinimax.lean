/- GID: D5/S3/Analytic/RightArcMinimax
   generality: G
   mirror-B: D5/B/S3/Analytic/RightArcMinimax
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: certify sharp three-scale elimination and the fifth-order planar coefficient -/

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace D5.S3.Analytic.RightArcMinimax

/-- Quadratic and quartic coefficients of c/sin(c) with cos(c)=cos(t)cos(rt). -/
noncomputable def multiplier2 (r : ℝ) := (1+r^2)/6
noncomputable def multiplier4 (r : ℝ) := (7*r^4-6*r^2+7)/360

/-- Coefficient products from sin(t)cos(rt) and cos(t)sin(rt). -/
theorem fifth_planar_cancellation (r : ℝ) :
    let e3 := -(1/6+r^2/2) + multiplier2 r
    let f3 := -(r/2+r^3/6) + r*multiplier2 r
    let e5 := (1/120+r^2/12+r^4/24) - (1/6+r^2/2)*multiplier2 r + multiplier4 r
    let f5 := (r/24+r^3/12+r^5/120) - (r/2+r^3/6)*multiplier2 r + r*multiplier4 r
    e3 = -r^2/3 ∧ f3 = -r/3 ∧ e3-r*f3 = 0 ∧ e5-r*f5 = r^2*(r^2-1)/45 := by
  dsimp [multiplier2,multiplier4]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def residual (A B x : ℝ) := x^5-A*x^2-B*x^3
def weight (a b : ℝ) := a^2*b^2*(b-a)
def numerator (x y z : ℝ) := x^2*y^2*z^2*(y-x)*(z-x)*(z-y)*(x+y+z)
def total (x y z : ℝ) := weight y z + weight x z + weight x y

theorem annihilating_row (x y z A B : ℝ) :
    weight y z*residual A B x-weight x z*residual A B y+weight x y*residual A B z =
    numerator x y z := by
  unfold weight residual numerator
  ring

private theorem weight_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < weight a b := by
  unfold weight
  exact mul_pos (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos (ha.trans hab))) (sub_pos.mpr hab)

/-- The exact three-scale minimax distance, with no search over coefficients. -/
theorem feasible_iff {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (E : ℝ) :
    (∃ A B, |residual A B x| ≤ E ∧ |residual A B y| ≤ E ∧ |residual A B z| ≤ E) ↔
      numerator x y z ≤ E*total x y z := by
  have hy := hx.trans hxy
  have hxz := hxy.trans hyz
  have hz := hy.trans hyz
  have w₁ := weight_pos hy hyz
  have w₂ := weight_pos hx hxz
  have w₃ := weight_pos hx hxy
  have ht : 0 < total x y z := by unfold total; positivity
  constructor
  · rintro ⟨A,B,h₁,h₂,h₃⟩
    have i := mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 w₁.le
    have j := mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 w₂.le
    have k := mul_le_mul_of_nonneg_left (abs_le.mp h₃).2 w₃.le
    unfold total
    linarith only [annihilating_row x y z A B,i,j,k]
  · intro bound
    let e := numerator x y z/total x y z
    have he : e ≤ E := (div_le_iff₀ ht).mpr bound
    have epos : 0 ≤ e := by
      have h1 := sub_pos.mpr hxy
      have h2 := sub_pos.mpr hxz
      have h3 := sub_pos.mpr hyz
      dsimp [e,numerator]
      positivity
    let B := ((y^5+e)/y^2-(x^5-e)/x^2)/(y-x)
    let A := (x^5-e)/x^2-B*x
    have hxv : residual A B x = e := by
      dsimp only [residual,A]
      field_simp
      ring
    have hyv : residual A B y = -e := by
      dsimp only [residual,A,B]
      field_simp [sub_ne_zero.mpr hxy.ne']
      ring
    have scale : e*total x y z = numerator x y z := by
      dsimp only [e]
      exact div_mul_cancel₀ _ ht.ne'
    have row := annihilating_row x y z A B
    rw [hxv,hyv,← scale] at row
    unfold total at row
    have hzv : residual A B z = e := by
      apply mul_left_cancel₀ w₃.ne'
      linarith only [row]
    exact ⟨A,B,by rwa [hxv,abs_of_nonneg epos],by rwa [hyv,abs_neg,abs_of_nonneg epos],
      by rwa [hzv,abs_of_nonneg epos]⟩

theorem equal_steps (E : ℝ) :
    (∃ A B, |residual A B 1| ≤ E ∧ |residual A B 2| ≤ E ∧ |residual A B 3| ≤ E) ↔
      216/29 ≤ E := by
  rw [feasible_iff (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)
    (by norm_num : (2:ℝ)<3)]
  norm_num [weight,total,numerator]
  constructor <;> intro h <;> linarith

noncomputable def poly (s z : ℝ) := z^5-5/3*(1+s+s^2)*z^3+5/2*s*(1+s)*z^2

theorem alternating_derivative (s z : ℝ) :
    HasDerivAt (poly s) (5*z*(z-s)*(z-1)*(z+1+s)) z := by
  unfold poly
  convert (((hasDerivAt_pow 5 z).sub ((hasDerivAt_pow 3 z).const_mul (5/3*(1+s+s^2)))).add
    ((hasDerivAt_pow 2 z).const_mul (5/2*s*(1+s)))) using 1 <;> first | rfl | ring

theorem alternating_values (s : ℝ) :
    poly s s + poly s 1 = -(s+1)*(4*s^4-9*s^3+4*s^2-9*s+4)/6 := by
  unfold poly
  ring

theorem reciprocal_equation {s : ℝ} (hs : s ≠ 0) :
    4*s^4-9*s^3+4*s^2-9*s+4 = s^2*(4*(s+1/s)^2-9*(s+1/s)-4) := by
  field_simp
  ring

end D5.S3.Analytic.RightArcMinimax
