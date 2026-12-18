/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness
   mirror-E: none(waiver:opposition-color-disphenoid-slice)
   anchors: []
   utility: none
   digest: Exact polynomial certificates for nonregular antipodal hyperideal stiffness.
-/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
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

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.ResidualLocalization

open Set Filter
open scoped RealInnerProductSpace

variable {f g k : ℝ → ℝ} {d ρ μ : ℝ}

/-- A twice differentiable initial ray with lower second derivative bound supplies
the convexity after subtracting the quadratic. Only the initial segment needs a Hessian. -/
theorem ray_shifted_convex
    (h₁ : ∀ t ∈ Icc 0 ρ, HasDerivAt f (g t) t)
    (h₂ : ∀ t ∈ Icc 0 ρ, HasDerivAt g (k t) t)
    (hμ : ∀ t ∈ Icc 0 ρ, μ ≤ k t) :
    ConvexOn ℝ (Icc 0 ρ) (fun t => f t - μ / 2 * t ^ 2) := by
  have hshift : ∀ t ∈ Icc 0 ρ,
      HasDerivAt (fun s => f s - μ / 2 * s ^ 2) (g t - μ * t) t := by
    intro t ht
    convert (h₁ t ht).sub (((hasDerivAt_id t).pow 2).const_mul (μ / 2)) using 1
    · rfl
    · norm_num [id]
      ring
  have hderiv : EqOn (deriv (fun t => f t - μ / 2 * t ^ 2)) (fun t => g t - μ * t) (Icc 0 ρ) :=
    fun t ht => (hshift t ht).deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 ρ) ?_ ?_ ?_ ?_
  · exact fun t ht => (hshift t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hshift t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · refine DifferentiableOn.congr ?_ (hderiv.mono interior_subset)
    intro t ht
    exact ((h₂ t (interior_subset ht)).sub ((hasDerivAt_id t).const_mul μ)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hderiv' : EqOn (deriv (fun t => f t - μ / 2 * t ^ 2))
        (fun t => g t - μ * t) (interior (Icc 0 ρ)) := hderiv.mono interior_subset
    have heq : deriv (fun t => f t - μ / 2 * t ^ 2) =ᶠ[nhds t] (fun t => g t - μ * t) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds ht) hderiv'
    change 0 ≤ deriv (deriv (fun t => f t - μ / 2 * t ^ 2)) t
    rw [heq.deriv_eq]
    have hlin : HasDerivAt (fun s => g s - μ * s) (k t - μ) t := by
      convert ((h₂ t (interior_subset ht)).sub ((hasDerivAt_id t).const_mul μ)) using 1
      · rfl
      · simp
    rw [hlin.deriv]
    exact sub_nonneg.mpr (hμ t (interior_subset ht))

/-- Positive curvature on the verified initial ray and convexity afterwards certify a
residual lower bound even when the candidate lies outside the geometric chamber. -/
theorem ray_derivative_lower_bound
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ)
    (hglobal : ConvexOn ℝ (Icc 0 d) f)
    (hinitial : ConvexOn ℝ (Icc 0 ρ) (fun t => f t - μ / 2 * t ^ 2))
    (h₁ : ∀ t ∈ Icc 0 (max d ρ), HasDerivAt f (g t) t)
    (hzero : g 0 = 0) :
    μ * min d ρ ≤ g d := by
  let a := min d ρ
  have ha₀ : 0 ≤ a := le_min hd hρ
  have haρ : a ≤ ρ := min_le_right .. 
  have had : a ≤ d := min_le_left ..
  have hshift : ∀ t ∈ Icc 0 ρ,
      HasDerivAt (fun s => f s - μ / 2 * s ^ 2) (g t - μ * t) t := by
    intro t ht
    convert (h₁ t ⟨ht.1, ht.2.trans (le_max_right d ρ)⟩).sub
      (((hasDerivAt_id t).pow 2).const_mul (μ / 2)) using 1
    · rfl
    · norm_num [id]
      ring
  have hstart := hinitial.monotoneOn_deriv
    (fun t ht => (hshift t ht).differentiableAt)
    (show 0 ∈ Icc 0 ρ from ⟨le_rfl,hρ⟩)
    (show a ∈ Icc 0 ρ from ⟨ha₀,haρ⟩) ha₀
  rw [(hshift 0 ⟨le_rfl,hρ⟩).deriv, (hshift a ⟨ha₀,haρ⟩).deriv, hzero] at hstart
  have hgrow := hglobal.monotoneOn_deriv
    (fun t ht => (h₁ t ⟨ht.1, ht.2.trans (le_max_left d ρ)⟩).differentiableAt)
    (show a ∈ Icc 0 d from ⟨ha₀,had⟩)
    (show d ∈ Icc 0 d from ⟨hd,le_rfl⟩) had
  rw [(h₁ a ⟨ha₀,had.trans (le_max_left d ρ)⟩).deriv,
      (h₁ d ⟨hd, le_max_left d ρ⟩).deriv] at hgrow
  dsimp [a] at *
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Turn a directional lower bound along a unit ray into a lower bound on the
Euclidean norm of the extended owner-angle residual. -/
theorem ray_residual_norm_lower_bound
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (v R : E) (hv : ‖v‖ = 1)
    (hglobal : ConvexOn ℝ (Icc 0 d) f)
    (h₁ : ∀ t ∈ Icc 0 (max d ρ), HasDerivAt f (g t) t)
    (h₂ : ∀ t ∈ Icc 0 ρ, HasDerivAt g (k t) t)
    (hμ : ∀ t ∈ Icc 0 ρ, μ ≤ k t)
    (hzero : g 0 = 0) (hend : g d = @inner ℝ E _ R v) :
    μ * min d ρ ≤ ‖R‖ := by
  have hi := ray_shifted_convex (fun t ht => h₁ t ⟨ht.1, ht.2.trans (le_max_right d ρ)⟩) h₂ hμ
  refine (ray_derivative_lower_bound hd hρ hglobal hi h₁ hzero).trans ?_
  rw [hend]
  simpa only [hv, mul_one] using real_inner_le_norm R v

/-- Below the certified residual threshold the candidate lies inside the
verified ball and its norm distance is bounded by residual divided by curvature. -/
theorem residual_below_threshold_localizes
    (hμ : 0 < μ) {R : ℝ} (hlower : μ * min d ρ ≤ R) (hsmall : R < μ * ρ) :
    d < ρ ∧ d ≤ R / μ := by
  have hdρ : d < ρ := by
    by_contra! h
    rw [min_eq_right h] at hlower
    linarith
  constructor
  · exact hdρ
  · rw [min_eq_left hdρ.le] at hlower
    exact (le_div_iff₀ hμ).mpr (by simpa [mul_comm] using hlower)

/-- From a convex extended energy and a Hessian lower bound inside a verified ball,
obtain an all-domain residual bound without assuming twice differentiability outside it. -/
theorem convex_energy_residual_lower_bound (U : Set E) (Φ : E → ℝ)
    (R : E → E) (H : E → E →L[ℝ] E) (x y : E) (hx : x ∈ U) (hy : y ∈ U)
    (hρ : 0 ≤ ρ) (hΦ : ConvexOn ℝ U Φ)
    (hG : ∀ z ∈ U, HasFDerivAt Φ (innerSL ℝ (R z)) z)
    (hH : ∀ z ∈ U, ‖z - x‖ ≤ ρ → HasFDerivAt R (H z) z)
    (hμ : ∀ z ∈ U, ‖z - x‖ ≤ ρ →
      ∀ v : E, ‖v‖ = 1 → μ ≤ @inner ℝ E _ (H z v) v)
    (hzero : R x = 0) :
    μ * min ‖y - x‖ ρ ≤ ‖R y‖ := by
  by_cases hxy : y = x
  · subst y
    simp [hρ]
  let d : ℝ := ‖y - x‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let v : E := d⁻¹ • (y - x)
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    change d⁻¹ * d = 1
    exact inv_mul_cancel₀ hd.ne'
  let a : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (x + v)
  have ha (t : ℝ) : a t = t • v + x := by
    simp [a, AffineMap.lineMap_apply_module']
  have haU : Icc 0 d ⊆ a ⁻¹' U := by
    intro t ht
    change a t ∈ U
    have heq : a t = AffineMap.lineMap x y (t / d) := by
      rw [ha, AffineMap.lineMap_apply_module']
      dsimp [v]
      rw [smul_smul, div_eq_mul_inv]
    rw [heq, AffineMap.lineMap_apply_module]
    refine hΦ.1 hx hy (sub_nonneg.mpr ((div_le_iff₀ hd).mpr ?_)) (div_nonneg ht.1 hd.le) ?_
    · simpa using ht.2
    · ring
  have had : a d = y := by
    rw [ha]
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, sub_add_cancel]
  have ha₀ : a 0 = x := by simp [ha]
  have hda (t : ℝ) : HasDerivAt a v t := by
    have hp : HasDerivAt (fun s : ℝ => s • v + x) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).add_const x
    convert hp using 1
    exact funext ha
  let b := min d ρ
  have hb : 0 ≤ b := le_min hd.le hρ
  have hbd : b ≤ d := min_le_left ..
  have hbρ : b ≤ ρ := min_le_right ..
  have hlocal (t : ℝ) (ht : t ∈ Icc 0 b) : ‖a t - x‖ ≤ ρ := by
    rw [ha, add_sub_cancel_right, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans hbρ
  let f := Φ ∘ a
  let g := fun t => @inner ℝ E _ (R (a t)) v
  let k := fun t => @inner ℝ E _ (H (a t) v) v
  have hcv : ConvexOn ℝ (Icc 0 d) f :=
    (hΦ.comp_affineMap a).subset haU (convex_Icc 0 d)
  have hg (t : ℝ) (ht : t ∈ Icc 0 (max d b)) : HasDerivAt f (g t) t := by
    rw [max_eq_left hbd] at ht
    exact (hG (a t) (haU ht)).comp_hasDerivAt t (hda t)
  have hk (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt g (k t) t := by
    have hRA := (hH (a t) (haU ⟨ht.1, ht.2.trans hbd⟩) (hlocal t ht)).comp_hasDerivAt t (hda t)
    have hp := (innerSL ℝ v : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hRA
    convert hp using 1
    · funext s
      exact real_inner_comm _ _
    · exact real_inner_comm _ _
  have hkb (t : ℝ) (ht : t ∈ Icc 0 b) : μ ≤ k t :=
    hμ (a t) (haU ⟨ht.1, ht.2.trans hbd⟩) (hlocal t ht) v hv
  have hgz : g 0 = 0 := by simp [g, ha₀, hzero]
  have hgn : g d = @inner ℝ E _ (R y) v := by simp [g, had]
  have hr := ray_residual_norm_lower_bound hd.le hb v (R y) hv hcv hg hk hkb hgz hgn
  rwa [min_eq_right hbd] at hr

/-- The literal cosine-cube endpoints certify a lower and an upper sine bound.
These square comparisons are exact and use no rounded roots. -/
theorem full_turn_endpoint_square_margins :
    (1 / 25 : ℝ)^2 <
      (1000868606929 / 10^12 : ℝ)^2 - 1 ∧
    (1825464148697 / 10^12 : ℝ)^2 - 1 < (31 / 20 : ℝ)^2 := by
  constructor <;> norm_num

/-- Sub-threshold residual certifies the concrete fixed-carrier length error
once the derivative and Hessian data have supplied the all-domain lower bound. -/
theorem full_turn_numerical_localization
    {dist res : ℝ} (hres : 0 ≤ res)
    (hlower : ((1 - 105 / 10^6) / 25) * min dist ((49761 / 10^17) / (31 / 20)) ≤ res)
    (hsmall : res ≤ 1 / 10^14) :
    dist < (49761 / 10^17) / (31 / 20) ∧ dist ≤ 26 * res := by
  have hpos : (0 : ℝ) < (1 - 105 / 10^6) / 25 := by norm_num
  have hthresh : (1 / 10^14 : ℝ) < ((1 - 105 / 10^6) / 25) * ((49761 / 10^17) / (31 / 20)) := by
    norm_num
  have hloc := residual_below_threshold_localizes hpos hlower (hsmall.trans_lt hthresh)
  refine ⟨hloc.1, hloc.2.trans ?_⟩
  have hn : (((1 - 105 / 10^6) / 25 : ℝ))⁻¹ ≤ 26 := by norm_num
  calc
    res / ((1 - 105 / 10^6) / 25) = (((1 - 105 / 10^6) / 25 : ℝ))⁻¹ * res := by ring
    _ ≤ 26 * res := mul_le_mul_of_nonneg_right hn hres

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.ResidualLocalization

open scoped BigOperators RealInnerProductSpace
open Set

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence

variable {E F T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype T]

theorem occurrence_energy_convex (Φ : T → F → ℝ) (S : T → E →L[ℝ] F)
    (U : Set E) (V : T → Set F) (hU : Convex ℝ U)
    (hs : ∀ t x, x ∈ U → S t x ∈ V t) (hΦ : ∀ t, ConvexOn ℝ (V t) (Φ t)) :
    ConvexOn ℝ U (fun x => ∑ t, Φ t (S t x)) := by
  refine ⟨hU, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [map_add, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => (hΦ t).2 (hs t _ hx) (hs t _ hy) ha hb hab

theorem occurrence_gradient (Φ : T → F → ℝ) (S : T → E →L[ℝ] F)
    (P : T → F →L[ℝ] E) (R : T → F → F) (κ x : E)
    (hAdj : ∀ t z v, ⟪P t z, v⟫ = ⟪z, S t v⟫)
    (hΦ : ∀ t, HasFDerivAt (Φ t) (innerSL ℝ (R t (S t x))) (S t x)) :
    HasFDerivAt (fun y => (∑ t, Φ t (S t y)) - ⟪κ, y⟫)
      (innerSL ℝ ((∑ t, P t (R t (S t x))) - κ)) x := by
  have hs := HasFDerivAt.sum (u := (Finset.univ : Finset T))
    (fun t _ => (hΦ t).comp x (S t).hasFDerivAt)
  have hD : innerSL ℝ ((∑ t, P t (R t (S t x))) - κ) =
      (∑ t, (innerSL ℝ (R t (S t x))).comp (S t)) - innerSL ℝ κ := by
    apply ContinuousLinearMap.ext
    intro v
    simp [hAdj]
  rw [hD]
  convert hs.sub (innerSL ℝ κ).hasFDerivAt using 1
  funext y
  simp

theorem occurrence_hessian (S : T → E →L[ℝ] F) (P : T → F →L[ℝ] E)
    (R : T → F → F) (H : T → F →L[ℝ] F) (κ x : E)
    (hR : ∀ t, HasFDerivAt (R t) (H t) (S t x)) :
    HasFDerivAt (fun y => (∑ t, P t (R t (S t y))) - κ)
      (∑ t, ((P t).comp (H t)).comp (S t)) x := by
  have hs := HasFDerivAt.sum (u := (Finset.univ : Finset T))
    (fun t _ => (P t).hasFDerivAt.comp x ((hR t).comp x (S t).hasFDerivAt))
  have he : (∑ t, ((P t).comp (H t)).comp (S t)) =
      (∑ t, (P t).comp ((H t).comp (S t))) := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  rw [he]
  convert hs.sub_const κ using 1
  funext y
  simp

theorem occurrence_hessian_coercive (S : T → E →L[ℝ] F)
    (P : T → F →L[ℝ] E) (H : T → F →L[ℝ] F) (α : ℝ) (hα : 0 ≤ α)
    (hAdj : ∀ t z v, ⟪P t z, v⟫ = ⟪z, S t v⟫)
    (hLocal : ∀ t z, α * ‖z‖^2 ≤ ⟪H t z, z⟫)
    (hCover : ∀ v, ‖v‖^2 ≤ ∑ t, ‖S t v‖^2) (v : E) :
    α * ‖v‖^2 ≤ ⟪(∑ t, ((P t).comp (H t)).comp (S t)) v, v⟫ := by
  calc
    _ ≤ α * ∑ t, ‖S t v‖^2 := mul_le_mul_of_nonneg_left (hCover v) hα
    _ = ∑ t, α * ‖S t v‖^2 := Finset.mul_sum ..
    _ ≤ ∑ t, ⟪H t (S t v), S t v⟫ := Finset.sum_le_sum fun t _ => hLocal t _
    _ = _ := by simp [hAdj, sum_inner]

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence

open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence

variable {A T J : Type*} [Fintype A] [Fintype T] [Fintype J]

/-- If each owner has k distinct occurrences, the occurrence restriction preserves at
least k times the squared Euclidean norm. Repeated owners in one tetrahedron are allowed. -/
theorem occurrence_norm_multi_cover (k : ℕ) (owner : T × J → A)
    (w : A × Fin k ↪ T × J) (hw : ∀ p, owner (w p) = p.1)
    (v : EuclideanSpace ℝ A) :
    (k : ℝ) * ‖v‖^2 ≤ ∑ t : T, ∑ j : J, (v (owner (t,j)))^2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  let f : T × J → ℝ := fun p => (v (owner p))^2
  have hsmall : (∑ p ∈ Finset.univ.map w, f p) ≤ ∑ p : T × J, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_map] at hsmall
  have he : (∑ p : A × Fin k, f (w p)) = (k : ℝ) * ∑ a : A, (v a)^2 := by
    simp only [f, hw, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [he, ← Finset.univ_product_univ, Finset.sum_product] at hsmall
  exact hsmall

noncomputable def occurrenceRestriction (owner : T × J → A) (t : T) :
    EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ J :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => PiLp.proj 2 (fun _ : A => ℝ) (owner (t,j))))

omit [Fintype A] [Fintype T] [Fintype J] in
theorem occurrenceRestriction_apply (owner : T × J → A) (t : T) (v : EuclideanSpace ℝ A)
    (j : J) : occurrenceRestriction owner t v j = v (owner (t,j)) := rfl

theorem occurrenceRestriction_multi_cover (k : ℕ) (owner : T × J → A)
    (w : A × Fin k ↪ T × J) (hw : ∀ p, owner (w p) = p.1)
    (v : EuclideanSpace ℝ A) :
    (k : ℝ) * ‖v‖^2 ≤ ∑ t : T, ‖occurrenceRestriction owner t v‖^2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq (occurrenceRestriction owner _ v), occurrenceRestriction_apply]
  exact occurrence_norm_multi_cover k owner w hw v


open scoped RealInnerProductSpace

/-- The adjoint scatters each local coordinate back to its owner, summing over
every occurrence if a tetrahedron repeats the same global edge. -/
noncomputable def occurrenceScatter [DecidableEq A] (owner : T × J → A) (t : T) :
    EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ A :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : A => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a => ∑ j : J with owner (t,j) = a,
      PiLp.proj 2 (fun _ : J => ℝ) j))

omit [Fintype A] [Fintype T] in
theorem occurrenceScatter_apply [DecidableEq A] (owner : T × J → A) (t : T)
    (z : EuclideanSpace ℝ J) (a : A) :
    occurrenceScatter owner t z a = ∑ j : J with owner (t,j) = a, z j := by
  change (∑ j : J with owner (t,j) = a, PiLp.proj 2 (fun _ : J => ℝ) j) z = _
  rw [sum_apply]
  rfl

omit [Fintype T] in
theorem occurrenceScatter_adjoint [DecidableEq A] (owner : T × J → A) (t : T)
    (z : EuclideanSpace ℝ J) (v : EuclideanSpace ℝ A) :
    ⟪occurrenceScatter owner t z, v⟫ = ⟪z, occurrenceRestriction owner t v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, occurrenceScatter_apply,
    occurrenceRestriction_apply, Finset.sum_mul]
  have h := Finset.sum_fiberwise (Finset.univ : Finset J) (fun j => owner (t,j))
    (fun j => z j * v (owner (t,j)))
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j hj => by
    rw [(Finset.mem_filter.mp hj).2]

/-- The normal operator of the whole occurrence map is exactly diagonal in
owner coordinates, with the physical occurrence counts as diagonal entries. -/
theorem occurrence_normal_diagonal [DecidableEq A]
    (owner : T × J → A) (v : EuclideanSpace ℝ A) (a : A) :
    ((∑ t : T, (occurrenceScatter owner t).comp (occurrenceRestriction owner t)) v) a =
      (∑ t : T, ((Finset.univ.filter (fun j : J => owner (t,j) = a)).card : ℝ)) * v a := by
  simp only [sum_apply, ContinuousLinearMap.comp_apply, WithLp.ofLp_sum, Finset.sum_apply,
    occurrenceScatter_apply, occurrenceRestriction_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have hh : (∑ j : J with owner (t,j) = a, v (owner (t,j))) =
      ∑ j : J with owner (t,j) = a, v a := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [hh, Finset.sum_const, nsmul_eq_mul]

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence.occurrence_energy_convex
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence.occurrence_gradient
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence.occurrence_hessian
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence.occurrenceScatter_adjoint
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence.occurrenceRestriction_multi_cover
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence.occurrence_hessian_coercive
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence.occurrence_normal_diagonal

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence

/-- Direct readout from the protected face-pair/orbit ledger. A local edge
has the complementary endpoints of its omitted face pair. -/
def literalOwnerRaw (p : Fin 160 × Fin 6) : Nat :=
  CFMPMixedSplice.orbitRows.findIdx (fun (a,b,row) =>
    let k := if a == 0 then 6-b else if a == 1 then 4-b else 0
    k == p.2.val && (if p.1.val < 80 then row.contains p.1.val
      else row.any (fun r => 80 + (CFMPMixedSplice.p[a]!)[r]! == p.1.val)))

def literalOwner (p : Fin 160 × Fin 6) : Fin 25 :=
  Fin.ofNat 25 (literalOwnerRaw p)

private def witnessRows : Array (Array ℕ) := #[
  #[5, 11, 17, 485, 491, 497], #[23, 29, 35, 41, 47, 53], #[4, 10, 16, 22, 28, 34], #[52, 94, 112, 148, 214, 532],
  #[256, 268, 358, 382, 448, 748], #[292, 334, 352, 388, 454, 772], #[3, 21, 27, 483, 501, 507], #[9, 15, 33, 39, 45, 51],
  #[75, 87, 99, 111, 153, 201], #[243, 261, 267, 723, 741, 747], #[315, 327, 339, 351, 393, 441], #[2, 38, 62, 116, 176, 236],
  #[8, 14, 20, 26, 32, 44], #[242, 278, 302, 356, 416, 476], #[248, 254, 260, 266, 272, 284], #[1, 7, 19, 31, 43, 49],
  #[13, 25, 79, 97, 103, 121], #[37, 61, 85, 133, 157, 163], #[241, 247, 259, 271, 277, 283], #[253, 265, 319, 337, 343, 361],
  #[0, 30, 36, 498, 636, 660], #[6, 12, 18, 24, 48, 54], #[42, 102, 114, 132, 174, 510], #[240, 270, 276, 738, 876, 900],
  #[246, 252, 258, 264, 282, 288]
]

def witnessCode (e : Fin 25) (i : Fin 6) := (witnessRows[e.val]!)[i.val]!

def witnessSlot (p : Fin 25 × Fin 6) : Fin 160 × Fin 6 :=
  (Fin.ofNat 160 (witnessCode p.1 p.2 / 6), Fin.ofNat 6 (witnessCode p.1 p.2 % 6))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem witnessSlot_owner_raw (p : Fin 25 × Fin 6) :
    literalOwnerRaw (witnessSlot p) = p.1.val := by
  rcases p with ⟨e,i⟩
  revert i
  fin_cases e <;> decide

theorem witnessSlot_owner (p : Fin 25 × Fin 6) : literalOwner (witnessSlot p) = p.1 := by
  apply Fin.ext
  simp [literalOwner, witnessSlot_owner_raw]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem witnessSlot_injective_row (e : Fin 25) :
    Function.Injective (fun i : Fin 6 => witnessSlot (e,i)) := by
  fin_cases e <;> decide

def literalMultiCover : Fin 25 × Fin 6 ↪ Fin 160 × Fin 6 where
  toFun := witnessSlot
  inj' := by
    rintro ⟨e,i⟩ ⟨f,j⟩ h
    have he : e = f := by
      change (e,i).1 = (f,j).1
      rw [← witnessSlot_owner (e,i), ← witnessSlot_owner (f,j), h]
    subst f
    exact Prod.ext rfl (witnessSlot_injective_row e h)



open scoped BigOperators RealInnerProductSpace

noncomputable def carrierRestrict := occurrenceRestriction literalOwner
noncomputable def carrierScatter := occurrenceScatter literalOwner

/-- All 25 physical edge owners occur at least six times in the literal
carrier. No independence assumption on the six coordinates within a cell. -/
theorem literal_carrier_sixfold_cover (v : EuclideanSpace ℝ (Fin 25)) :
    6 * ‖v‖^2 ≤ ∑ t : Fin 160, ‖carrierRestrict t v‖^2 := by
  simpa only [Nat.cast_ofNat, carrierRestrict] using
    occurrenceRestriction_multi_cover 6 literalOwner literalMultiCover witnessSlot_owner v

/-- The physical incidence maps turn a common local co-volume Hessian bound
into a global bound six times as large. The local geometric Hessians are inputs. -/
theorem literal_carrier_hessian_bound
    (H : Fin 160 → EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6))
    (α : ℝ) (hα : 0 ≤ α)
    (hLocal : ∀ t z, α * ‖z‖^2 ≤ ⟪H t z, z⟫)
    (v : EuclideanSpace ℝ (Fin 25)) :
    (6*α) * ‖v‖^2 ≤ ⟪(∑ t, ((carrierScatter t).comp (H t)).comp (carrierRestrict t)) v, v⟫ := by
  have hh := mul_le_mul_of_nonneg_left (literal_carrier_sixfold_cover v) hα
  calc
    _ = α * (6 * ‖v‖^2) := by ring
    _ ≤ α * ∑ t, ‖carrierRestrict t v‖^2 := hh
    _ = ∑ t, α * ‖carrierRestrict t v‖^2 := Finset.mul_sum ..
    _ ≤ ∑ t, ⟪H t (carrierRestrict t v), carrierRestrict t v⟫ :=
      Finset.sum_le_sum fun t _ => hLocal t _
    _ = _ := by
      simp [carrierRestrict, carrierScatter, sum_inner, occurrenceScatter_adjoint]

#print axioms witnessSlot_owner_raw
#print axioms literal_carrier_sixfold_cover
#print axioms literal_carrier_hessian_bound

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidStiffness.Occurrence
