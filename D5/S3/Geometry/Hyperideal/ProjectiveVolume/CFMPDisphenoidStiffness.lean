/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness
   mirror-E: none(waiver:opposition-color-disphenoid-slice)
   anchors: []
   utility: none
   digest: Exact polynomial certificates for nonregular antipodal hyperideal stiffness.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness

variable {K : Type*} [CommRing K]
def d (x y z : K) := x^2+y^2+z^2+2*x*y*z-1
def a (x y z : K) := 1-x+y+z
def t (x y z : K) := (x+y+z-1)*a x y z*a y x z*a z x y
def n (x y z : K) := -x^3+x*y^2+x*z^2+x+2*y*z
def w (x : K) := 1-x^2
def e (x y z : K) := t x y z-2*d x y z*w x
def f (x y z : K) := 2*w x*n z x y
def u (x y z : K) := d x y z+2*w x
def v (x z : K) := -2*w x*z

/-- The cofactor ratio exceeds one in the positive hyperideal chamber. -/
theorem cofactor_excess (x y z : K) :
    n x y z-d x y z = (1-x)*a y x z*a z x y := by
  unfold n d a
  ring

/-- All three lengths have the same ratio of their hyperbolic sine to the
sine of the corresponding angle. -/
theorem common_sine_numerator (x y z : K) :
    n x y z^2-(d x y z)^2 = t x y z*w x := by
  unfold n d t a w
  ring

/-- A nonregular angle-to-length quotient derivative, with denominators removed. -/
theorem quotient_diagonal (x y z : K) :
    (-3*x^2+y^2+z^2+1)*d x y z-n x y z*(2*x+2*y*z) =
      -e x y z := by
  unfold e t a n d w
  ring

/-- Exact off-diagonal quotient derivative. -/
theorem quotient_off_diagonal (x y z : K) :
    (2*x*y+2*z)*d x y z-n x y z*(2*y+2*x*z) =
      -f x y z := by
  unfold f n d w
  ring

/-- The normalized even angle-to-length block and its proposed inverse agree
in the diagonal entry of the product after clearing denominators. -/
theorem even_inverse_diagonal (x y z : K) :
    e x y z*u x y z+f x y z*v y z+f x z y*v z y =
      t x y z*d x y z := by
  unfold e f u v t d n a w
  ring

/-- The same product has vanishing off-diagonal entries. Relabeling the three
colors gives all remaining entries. -/
theorem even_inverse_off_diagonal (x y z : K) :
    e x y z*v x z+f x y z*u y x z+f x z y*v z x = 0 := by
  unfold e f u v t d n a w
  ring

/-- Opposite-odd inverse-Gram perturbations collapse to one scalar;
the physical opposite incidence reverses this angle-cosine derivative. -/
theorem odd_inverse_cofactor (A B C D : K) :
    -(A*(A^2+B^2-C^2-D^2))+2*B*(A*B-C*D) =
      -(A^3-A*(B^2+C^2+D^2)+2*B*C*D) := by
  ring

/-- An exact even principal-minor identity. -/
theorem even_principal_minor (x y z : K) :
    e x y z*e y x z - f x y z*f y x z =
      t x y z*d x y z*(d x y z+2*w z) := by
  unfold e f t n d a w
  ring

/-- The determinant of the unnormalized opposite-even block. -/
theorem even_determinant (x y z : K) :
    e x y z*(e y x z*e z x y-f y z x*f z y x) -
      f x y z*(f y x z*e z x y-f y z x*f z x y) +
      f x z y*(f y x z*f z y x-e y x z*f z x y) =
      (t x y z)^2*(d x y z)^2 := by
  unfold e f t n d a w
  ring

#print axioms even_principal_minor
#print axioms even_determinant

#print axioms cofactor_excess
#print axioms common_sine_numerator
#print axioms quotient_diagonal
#print axioms quotient_off_diagonal
#print axioms even_inverse_diagonal
#print axioms even_inverse_off_diagonal
#print axioms odd_inverse_cofactor
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.CuspCoordinates

section Decoration
variable {K : Type*} [Field K] [CharZero K]

/-- Six edge shifts are endpoint sums exactly when their three opposite sums agree. -/
theorem opposite_sums_iff_decoration (a b c d e f : K) :
    (a+f=b+e ∧ a+f=c+d) ↔
      ∃ p q r s : K, a=p+q ∧ b=p+r ∧ c=p+s ∧ d=q+r ∧ e=q+s ∧ f=r+s := by
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨(a+b-d)/2,(a+d-b)/2,(b+d-a)/2,c-(a+b-d)/2,?_,?_,?_,?_,?_,?_⟩
    · ring
    · ring
    · ring
    · ring
    · linear_combination -h₁+h₂
    · linear_combination h₂
  · rintro ⟨p,q,r,s,ha,hb,hc,hd,he,hf⟩
    rw [ha,hb,hc,hd,he,hf]
    constructor <;> ring

/-- The vertex parameter extracted from a glued triangular face is intrinsic. -/
theorem face_decoration_recovery (p q r : K) :
    ((p+q)+(p+r)-(q+r))/2 = p := by ring

end Decoration

section LorentzCut


/-- The genuine polar cuts are disjoint whenever the two-vertex Gram block
has strictly negative determinant. Inputs are nonnegative projective ray weights. -/
theorem two_cuts_disjoint {d e r x y : ℝ}
    (he : 0 < e) (hr : 0 < r)
    (hx : 0 ≤ x) (hxy : x+y > 0)
    (hm : d*e < r^2) (h₁ : r*y ≤ d*x) (h₂ : r*x ≤ e*y) : False := by
  have hx' : 0 < x := by
    by_contra! h
    have hzero : x = 0 := le_antisymm h hx
    rw [hzero,mul_zero] at h₁
    have : y ≤ 0 := nonpos_of_mul_nonpos_right h₁ hr
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₁ he.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hr.le
  have h₅ : r^2*x ≤ (d*e)*x := by
    calc
      r^2*x = r*(r*x) := by ring
      _ ≤ r*(e*y) := h₄
      _ = e*(r*y) := by ring
      _ ≤ e*(d*x) := h₃
      _ = (d*e)*x := by ring
  exact (not_lt_of_ge h₅) (mul_lt_mul_of_pos_right hm hx')

/-- The polar cut-point on the local axis has strictly negative Lorentz norm. -/
theorem cut_point_timelike {d e r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hm : d*e < r^2) :
    d - 2*r*(d/r) + e*(d/r)^2 < 0 := by
  have h : d - 2*r*(d/r) + e*(d/r)^2 = d*(d*e-r^2)/r^2 := by
    field_simp [hr.ne']
    ring
  rw [h]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd (sub_neg.mpr hm)) (sq_pos_of_pos hr)

/-- Squared normalized Lorentz pairing gives the exact shared cosh length. -/
theorem cut_pair_squared_distance {d e r : ℝ} (hr : r ≠ 0) :
    let X := d-2*r*(d/r)+e*(d/r)^2
    let Y := e-2*r*(e/r)+d*(e/r)^2
    let Z := -r+d*(e/r)+e*(d/r)-r*(d/r)*(e/r)
    d*e*Z^2 = r^2*X*Y := by
  dsimp
  field_simp [hr]
  ring

end LorentzCut

section Jacobi
variable {K : Type*} [CommRing K]

/-- Write H=[[u,vᵀ],[v,B]]. On the cusp the lower block may be invertible;
this denominator-free form holds even when B is singular. -/
def blockDet (u m n p a b c d e f : K) :=
  u*(a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2)
    -(m^2*(b*c-f^2)+n^2*(a*c-e^2)+p^2*(a*b-d^2)
      +2*m*n*(e*f-c*d)+2*m*p*(d*f-b*e)+2*n*p*(d*e-a*f))

set_option maxHeartbeats 1200000 in
/-- Jacobi's identity at a general vertex Gram: the complementary 3×3
adjugate block determinant has the *exact* diagonal vertex factor u. -/
theorem generic_vertex_jacobi (u m n p a b c d e f : K) :
    let A := u*(b*c-f^2)-n^2*c-p^2*b+2*n*p*f
    let B := u*(a*c-e^2)-m^2*c-p^2*a+2*m*p*e
    let C := u*(a*b-d^2)-m^2*b-n^2*a+2*m*n*d
    let D := u*(e*f-c*d)+m*n*c+p^2*d-m*p*f-n*p*e
    let E := u*(d*f-b*e)+m*p*b+n^2*e-m*n*f-n*p*d
    let F := u*(d*e-a*f)+n*p*a+m^2*f-m*n*e-m*p*d
    A*B*C+2*D*E*F-A*F^2-B*E^2-C*D^2 = u*(blockDet u m n p a b c d e f)^2 := by
  dsimp [blockDet]
  ring
end Jacobi

section Angular
open Real
/-- Factorization of the vertex link principal angular minor.  At a nondegenerate
ideal vertex only the first factor vanishes. -/
theorem angular_minor_factor (a b c : ℝ) :
    1-cos a^2-cos b^2-cos c^2-2*cos a*cos b*cos c =
      (-cos (a+b)-cos c)*(cos (a-b)+cos c) := by
  rw [Real.cos_add,Real.cos_sub]
  linear_combination
    (cos b^2-1) * (Real.sin_sq_add_cos_sq a) -
      sin a^2 * (Real.sin_sq_add_cos_sq b)
end Angular

#print axioms angular_minor_factor

#print axioms opposite_sums_iff_decoration
#print axioms face_decoration_recovery
#print axioms two_cuts_disjoint
#print axioms cut_pair_squared_distance
#print axioms cut_point_timelike
#print axioms generic_vertex_jacobi
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.CuspCoordinates

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.FullTurnIntervalArithmetic

/-- Sign of every physical three-vertex principal minor. -/
theorem principal_three_negative (a b c : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    1-a^2-b^2-c^2-2*a*b*c < 0 := by
  have hA : 0 < (a-1)*(a+1) := mul_pos (by linarith) (by linarith)
  have hB : 0 ≤ b^2 := sq_nonneg b
  have hC : 0 ≤ c^2 := sq_nonneg c
  have hP : 0 < a*b*c := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  nlinarith only [hA,hB,hC,hP]

/-- Lorentz norm and pairing of the two retained endpoints in normalized
vertex-ray coordinates. The normalized negative pairing has hyperbolic
cosine c, independently of the embedding of this two-plane. -/
theorem cut_point_pairing (c : ℝ) (hc : 1<c) :
    1 - 2*c*(1/c) + (1/c)^2 = -(1-1/c^2) ∧
    -(2/c-c-c*(1/c)^2) = c*(1-1/c^2) := by
  have hn : c ≠ 0 := by linarith
  constructor
  · field_simp [hn]
    ring
  · field_simp [hn]
    ring

theorem native_contraction_budget :
    let scale : ℚ := 1237940039285380274899124224
    let displacement : ℚ := 607622422332489/scale
    let slope : ℚ := 129973673854765401670315/scale
    let radius : ℚ := 1/10^10
    slope < 1 ∧ displacement + slope*radius < radius := by
  norm_num

/-- Reserve a uniform half-radius target change and 10^5 Jacobian bound
for the phase-rotated residual. The geometric derivative comparison is separate. -/
theorem native_uniform_perturbation_budget :
    let scale : ℚ := 1237940039285380274899124224
    let displacement : ℚ := 607622422332489/scale
    let slope : ℚ := 129973673854765401670315/scale
    let radius : ℚ := 1/10^10
    let eta : ℚ := radius/2
    slope + 100000*eta < 1 ∧
      displacement + eta + (slope+100000*eta)*radius < radius := by
  norm_num

#print axioms principal_three_negative
#print axioms cut_point_pairing
#print axioms native_contraction_budget
#print axioms native_uniform_perturbation_budget
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.FullTurnIntervalArithmetic

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.CFMPClosedBall

open Set Metric

theorem certified_fixed_point {E : Type*} [MetricSpace E] [CompleteSpace E]
    (T : E → E) (c : E) (r : ℝ) (q : NNReal) (hr : 0 ≤ r) (hq : q < 1)
    (hLip : LipschitzOnWith q T (closedBall c r))
    (hbudget : dist (T c) c + (q : ℝ)*r ≤ r) :
    ∃ x ∈ closedBall c r, Function.IsFixedPt T x := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hm : MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    apply mem_closedBall.mpr
    calc
      dist (T x) c ≤ dist (T x) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ (q : ℝ) * dist x c + dist (T c) c :=
        add_le_add (hLip.dist_le_mul x hx c hc) le_rfl
      _ ≤ r := by
        have h := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) q.coe_nonneg
        linarith only [h,hbudget]
  have hcon : ContractingWith q (hm.restrict T (closedBall c r) (closedBall c r)) := by
    refine ⟨hq,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact hLip.dist_le_mul x x.property y y.property
  obtain ⟨x,hx,hfix,_,_⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hcon hc (edist_ne_top _ _)
  exact ⟨x,hx,hfix⟩

theorem certified_residual_zero {E : Type*}
    [AddGroup E] [MetricSpace E] [CompleteSpace E]
    (F Y : E → E) (Y0 : Y 0 = 0) (Yinj : Function.Injective Y)
    (c : E) (r : ℝ) (q : NNReal) (hr : 0 ≤ r) (hq : q < 1)
    (hLip : LipschitzOnWith q (fun x => x - Y (F x)) (closedBall c r))
    (hbudget : dist (c - Y (F c)) c + (q : ℝ)*r ≤ r) :
    ∃ x ∈ closedBall c r, F x = 0 := by
  obtain ⟨x,hx,he⟩ := certified_fixed_point _ _ _ _ hr hq hLip hbudget
  refine ⟨x,hx,Yinj ?_⟩
  rw [Y0]
  exact (sub_eq_self.mp he.eq)

#print axioms certified_fixed_point
#print axioms certified_residual_zero
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.CFMPClosedBall
