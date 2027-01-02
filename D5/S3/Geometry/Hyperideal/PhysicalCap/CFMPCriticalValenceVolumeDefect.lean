/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCriticalValenceVolumeDefect
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPCriticalValenceVolumeDefect
   mirror-E: none(waiver:exact-critical-angle-gram-and-defect-certificate)
   anchors: []
   utility: none
   digest: Exact dihedral Gram determinant improvement on the critical angle cube and adaptive endpoint defect budget. -/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Matrix
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPCriticalValenceVolumeDefect

noncomputable section

/-- Actual complementary edge angle Gram in the extremal-adjacent
configuration: x=a, y=u=v=t, p and q arbitrary. -/
def angleGram (a t p q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -q, -p, -t;
     -q, 1, -t, -t;
     -p, -t, 1, -a;
     -t, -t, -a, 1]

def delta (a t p q : ℝ) : ℝ := -(angleGram a t p q).det

def deltaPoly (a b p q : ℝ) : ℝ :=
  -a^2*q^2 + a^2 + 2*a*b^2*q + 2*a*b^2 + 2*a*b*p*q + 2*a*b*p -
  b^4 + 2*b^3*p - b^2*p^2 + 2*b^2*q + 3*b^2 + 2*b*p*q +
  p^2 + q^2 - 1

theorem delta_eq_poly (a b p q : ℝ) : delta a b p q = deltaPoly a b p q := by
  unfold delta angleGram deltaPoly
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem endpoint_det (a p q : ℝ) :
    delta a 1 p q = (1+a)*(1+q)*(1+a+2*p+(1-a)*q) := by
  rw [delta_eq_poly]
  unfold deltaPoly
  ring

def b0 (x : ℝ) : ℝ := (1-x)^2
def b1 (x : ℝ) : ℝ := 2*x*(1-x)
def b2 (x : ℝ) : ℝ := x^2

/-- Literal multidegree-(2,2,2) Bernstein expansion from the angle
Gram determinant. -/
def bernstein (x y z : ℝ) : ℝ :=
  (50361/160000:ℝ) * b0 x * b0 y * b0 z +
  (50571/160000:ℝ) * b0 x * b0 y * b1 z +
  (47841/160000:ℝ) * b0 x * b0 y * b2 z +
  (99/320:ℝ) * b0 x * b1 y * b0 z +
  (1959/6400:ℝ) * b0 x * b1 y * b1 z +
  (4551/16000:ℝ) * b0 x * b1 y * b2 z +
  (27/100:ℝ) * b0 x * b2 y * b0 z +
  (2097/8000:ℝ) * b0 x * b2 y * b1 z +
  (1887/8000:ℝ) * b0 x * b2 y * b2 z +
  (50571/160000:ℝ) * b1 x * b0 y * b0 z +
  (104551/320000:ℝ) * b1 x * b0 y * b1 z +
  (25863/80000:ℝ) * b1 x * b0 y * b2 z +
  (1959/6400:ℝ) * b1 x * b1 y * b0 z +
  (39887/128000:ℝ) * b1 x * b1 y * b1 z +
  (96977/320000:ℝ) * b1 x * b1 y * b2 z +
  (2097/8000:ℝ) * b1 x * b2 y * b0 z +
  (42003/160000:ℝ) * b1 x * b2 y * b1 z +
  (9953/40000:ℝ) * b1 x * b2 y * b2 z +
  (47841/160000:ℝ) * b2 x * b0 y * b0 z +
  (25863/80000:ℝ) * b2 x * b0 y * b1 z +
  (34077/100000:ℝ) * b2 x * b0 y * b2 z +
  (4551/16000:ℝ) * b2 x * b1 y * b0 z +
  (96977/320000:ℝ) * b2 x * b1 y * b1 z +
  (31487/100000:ℝ) * b2 x * b1 y * b2 z +
  (1887/8000:ℝ) * b2 x * b2 y * b0 z +
  (9953/40000:ℝ) * b2 x * b2 y * b1 z +
  (203981/800000:ℝ) * b2 x * b2 y * b2 z

theorem bernstein_identity (x y z : ℝ) :
    (4/5:ℝ)*delta (1/2+7/20*x) 1 (1/2+7/20*y) (1/2+7/20*z) -
    delta (1/2+7/20*x) (17/20) (1/2+7/20*y) (1/2+7/20*z) =
    bernstein x y z := by
  simp only [delta_eq_poly, deltaPoly, bernstein, b0, b1, b2]
  ring

theorem bernstein_nonneg (x y z : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ bernstein x y z := by
  have hx' : 0 ≤ 1-x := sub_nonneg.mpr hx1
  have hy' : 0 ≤ 1-y := sub_nonneg.mpr hy1
  have hz' : 0 ≤ 1-z := sub_nonneg.mpr hz1
  unfold bernstein b0 b1 b2
  positivity

theorem critical_box_det (a p q : ℝ)
    (ha0 : 1/2 ≤ a) (ha1 : a ≤ 17/20)
    (hp0 : 1/2 ≤ p) (hp1 : p ≤ 17/20)
    (hq0 : 1/2 ≤ q) (hq1 : q ≤ 17/20) :
    delta a (17/20) p q ≤ (4/5:ℝ)*delta a 1 p q := by
  let x := (a-1/2)*20/7
  let y := (p-1/2)*20/7
  let z := (q-1/2)*20/7
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  have ha : 1/2+7/20*x = a := by dsimp [x]; ring
  have hp : 1/2+7/20*y = p := by dsimp [y]; ring
  have hq : 1/2+7/20*z = q := by dsimp [z]; ring
  have hh := bernstein_identity x y z
  rw [ha,hp,hq] at hh
  linarith [bernstein_nonneg x y z hx0 hx1 hy0 hy1 hz0 hz1,hh]

/-- Increasing x on the interval 0 <= x <= X <= c increases
x/(x+c)^2. The proof is exact algebra, not derivative sampling. -/
theorem ratio_mono (x X c : ℝ)
    (hx : 0 ≤ x) (hX : x ≤ X) (hc : X ≤ c) (hcpos : 0 < c) :
    x/(x+c)^2 ≤ X/(X+c)^2 := by
  have hX0 : 0 ≤ X := le_trans hx hX
  have hxc : 0 < (x+c)^2 := by positivity
  have hXc : 0 < (X+c)^2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hX hX0
  have h2 := mul_le_mul_of_nonneg_left hc hX0
  have h3 := mul_le_mul_of_nonneg_right hc hcpos.le
  have h4 : 0 ≤ c^2-X*x := by nlinarith
  apply (div_le_div_iff₀ hxc hXc).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hX) h4]

/-- Actual endpoint rectangle obstruction: any exceptional rectangle
inside a pair-coordinate triangle occupies at most 3/20 of its area. -/
theorem bad_rectangle_budget (x y g : ℝ)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx1 : x ≤ 161/1000) (hy1 : y ≤ 157/1000)
    (hg : 268/1000 ≤ g) :
    2*x*y/(x+y+g)^2 < 3/20 := by
  have hG0 : 0 < (268/1000 : ℝ) := by norm_num
  have hg0 : 0 < g := lt_of_lt_of_le hG0 hg
  have hd1 : 0 < (x+y+268/1000)^2 := by positivity
  have hd2 : 0 < (x+y+g)^2 := by positivity
  have hg1 : (x+y+268/1000)^2 ≤ (x+y+g)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 2*x+2*y+g+268/1000 by positivity)]
  have hstep0 : 2*x*y/(x+y+g)^2 ≤ 2*x*y/(x+y+268/1000)^2 :=
    div_le_div_of_nonneg_left (by positivity) hd1 hg1
  have hstep1 : 2*x*y/(x+y+268/1000)^2 ≤ 2*(161/1000)*y/(161/1000+y+268/1000)^2 := by
    have hh := ratio_mono x (161/1000) (y+268/1000) hx0 hx1 (by linarith) (by positivity)
    calc
      _ = 2*y*(x/(x+(y+268/1000))^2) := by ring
      _ ≤ 2*y*((161/1000)/(161/1000+(y+268/1000))^2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have hstep2 : 2*(161/1000)*y/(161/1000+y+268/1000)^2 ≤
      2*(161/1000)*(157/1000)/(161/1000+157/1000+268/1000)^2 := by
    have hh := ratio_mono y (157/1000) (161/1000+268/1000) hy0 hy1 (by norm_num) (by norm_num)
    calc
      _ = 2*(161/1000)*(y/(y+(161/1000+268/1000))^2) := by ring
      _ ≤ 2*(161/1000)*((157/1000)/(157/1000+(161/1000+268/1000))^2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have hfinal : (2:ℝ)*(161/1000)*(157/1000)/(161/1000+157/1000+268/1000)^2 < 3/20 := by norm_num
  exact lt_of_le_of_lt (le_trans hstep0 (le_trans hstep1 hstep2)) hfinal

/-- The exceptional-region loss still leaves the required adjacent
coefficient, before the true incidence integral. -/
theorem integrated_adjacent_budget (bad : ℝ) (h : bad ≤ 3/20) :
    206/1000 ≤ (21/100)*(1-bad)+(189/1000)*bad := by linarith

def Uo (x : Fin 6 → ℝ) : ℝ :=
  (x 0-x 5)^2+(x 1-x 4)^2+(x 2-x 3)^2

def Ua (x : Fin 6 → ℝ) : ℝ :=
  (x 0-x 1)^2+(x 0-x 2)^2+(x 0-x 3)^2+(x 0-x 4)^2+
  (x 1-x 2)^2+(x 1-x 3)^2+(x 1-x 5)^2+
  (x 2-x 4)^2+(x 2-x 5)^2+(x 3-x 4)^2+(x 3-x 5)^2+(x 4-x 5)^2

def defect (x : Fin 6 → ℝ) : ℝ :=
  (x 0+x 5-(x 1+x 4))^2+
  (x 0+x 5-(x 2+x 3))^2+
  (x 1+x 4-(x 2+x 3))^2+Uo x

theorem six_slot_defect_identity (x : Fin 6 → ℝ) : defect x = Ua x-Uo x := by
  unfold defect Ua Uo
  ring

theorem adjacency_pays_opposite (x : Fin 6 → ℝ) : 2*Uo x ≤ Ua x := by
  have hh := six_slot_defect_identity x
  unfold defect at hh
  nlinarith only [hh,sq_nonneg (x 0+x 5-(x 1+x 4)),
    sq_nonneg (x 0+x 5-(x 2+x 3)),sq_nonneg (x 1+x 4-(x 2+x 3))]

/-- Exact integrated global coefficient obtained from the two
Hessian envelope constants and the literal tetrahedral edge pairs. -/
theorem volume_defect_budget (x : Fin 6 → ℝ) :
    (3/4000:ℝ)*defect x ≤ ((206/1000)*Ua x-(409/1000)*Uo x)/4 := by
  linarith [six_slot_defect_identity x, adjacency_pays_opposite x]

theorem defect_scale_budget (x y : Fin 6 → ℝ)
    (h : Ua y ≤ 4*Ua x) : defect y ≤ 8*defect x := by
  have ho : 0 ≤ Uo y := by unfold Uo; positivity
  linarith [six_slot_defect_identity x,six_slot_defect_identity y,adjacency_pays_opposite x]

#print axioms ratio_mono
#print axioms bad_rectangle_budget
#print axioms integrated_adjacent_budget
#print axioms six_slot_defect_identity
#print axioms adjacency_pays_opposite
#print axioms volume_defect_budget
#print axioms defect_scale_budget
#print axioms delta_eq_poly
#print axioms endpoint_det
#print axioms bernstein_identity
#print axioms bernstein_nonneg
#print axioms critical_box_det

end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPCriticalValenceVolumeDefect
