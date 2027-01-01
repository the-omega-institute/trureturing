/- GID: D5/S3/Combinatorics/Geometry/ConvexPacking/NearEqualDiskObjectiveSeparation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/ConvexPacking/NearEqualDiskObjectiveSeparation
   mirror-E: none(waiver:exact-near-equal-disk-geometry-core)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Ring.Defs]
   utility: none
   digest: Exact scaled six-circle alternative packing, placement derivatives and container-limit obstruction. -/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace D5.S3.Combinatorics.Geometry.ConvexPacking.NearEqualDiskObjectiveSeparation
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Six actual centers multiplied by b^2, q^2=b^2-1. -/
def scaledPoint (b q : K) : Fin 6 → K × K
  | 0 => (2*b^2, q*(0))
  | 1 => (b^2, q*(b^2))
  | 2 => (2*(2-b^2), q*(4))
  | 3 => (4-3*b^2, q*(4-b^2))
  | 4 => (-b^2, q*(-b^2))
  | 5 => (b^2, q*(-b^2))
def diskRadius (b : K) : Fin 6 → K
  | 0 => b-1
  | 1 => 1
  | 2 => b-1
  | 3 => 1
  | 4 => 1
  | 5 => 1
def sqDist (p p' : K × K) : K := (p.1-p'.1)^2+(p.2-p'.2)^2
def scaledSlack (b q : K) (i j : Fin 6) : K :=
  sqDist (scaledPoint b q i) (scaledPoint b q j)-b^4*(diskRadius b i+diskRadius b j)^2
def expectedSlack (b : K) : Fin 6 → Fin 6 → K
  | 0, 0 => -b^4*(2*(b-1))^2
  | 0, 1 => 0
  | 0, 2 => 4*(b-1)*(4+4*b+b^2-b^3)*b^2
  | 0, 3 => 16*(b-1)*(b+1)*b^2
  | 0, 4 => 8*b^4
  | 0, 5 => 0
  | 1, 0 => 0
  | 1, 1 => -b^4*(2*(1))^2
  | 1, 2 => 0
  | 1, 3 => 4*(b^2-2)*b^4
  | 1, 4 => 4*(b-1)*(b+1)*b^4
  | 1, 5 => 4*(b^2-2)*b^4
  | 2, 0 => 4*(b-1)*(4+4*b+b^2-b^3)*b^2
  | 2, 1 => 0
  | 2, 2 => -b^4*(2*(b-1))^2
  | 2, 3 => 0
  | 2, 4 => 8*b^4
  | 2, 5 => 16*(b-1)*(b+1)*b^2
  | 3, 0 => 16*(b-1)*(b+1)*b^2
  | 3, 1 => 4*(b^2-2)*b^4
  | 3, 2 => 0
  | 3, 3 => -b^4*(2*(1))^2
  | 3, 4 => 0
  | 3, 5 => 4*(3*b^2-4)*b^2
  | 4, 0 => 8*b^4
  | 4, 1 => 4*(b-1)*(b+1)*b^4
  | 4, 2 => 8*b^4
  | 4, 3 => 0
  | 4, 4 => -b^4*(2*(1))^2
  | 4, 5 => 0
  | 5, 0 => 0
  | 5, 1 => 4*(b^2-2)*b^4
  | 5, 2 => 16*(b-1)*(b+1)*b^2
  | 5, 3 => 4*(3*b^2-4)*b^2
  | 5, 4 => 0
  | 5, 5 => -b^4*(2*(1))^2

theorem scaledSlack_eq (b q : K) (hq : q*q=b*b-1) (i j : Fin 6) :
    scaledSlack b q i j = expectedSlack b i j := by
  fin_cases i <;> fin_cases j
  · change ((2*b^2)-(2*b^2))^2+(q*(0)-q*(0))^2-b^4*((b-1)+(b-1))^2 = -b^4*(2*(b-1))^2
    ring
  · change ((2*b^2)-(b^2))^2+(q*(0)-q*(b^2))^2-b^4*((b-1)+(1))^2 = 0
    linear_combination ((0)-(b^2))^2 * hq
  · change ((2*b^2)-(2*(2-b^2)))^2+(q*(0)-q*(4))^2-b^4*((b-1)+(b-1))^2 = 4*(b-1)*(4+4*b+b^2-b^3)*b^2
    linear_combination ((0)-(4))^2 * hq
  · change ((2*b^2)-(4-3*b^2))^2+(q*(0)-q*(4-b^2))^2-b^4*((b-1)+(1))^2 = 16*(b-1)*(b+1)*b^2
    linear_combination ((0)-(4-b^2))^2 * hq
  · change ((2*b^2)-(-b^2))^2+(q*(0)-q*(-b^2))^2-b^4*((b-1)+(1))^2 = 8*b^4
    linear_combination ((0)-(-b^2))^2 * hq
  · change ((2*b^2)-(b^2))^2+(q*(0)-q*(-b^2))^2-b^4*((b-1)+(1))^2 = 0
    linear_combination ((0)-(-b^2))^2 * hq
  · change ((b^2)-(2*b^2))^2+(q*(b^2)-q*(0))^2-b^4*((1)+(b-1))^2 = 0
    linear_combination ((b^2)-(0))^2 * hq
  · change ((b^2)-(b^2))^2+(q*(b^2)-q*(b^2))^2-b^4*((1)+(1))^2 = -b^4*(2*(1))^2
    ring
  · change ((b^2)-(2*(2-b^2)))^2+(q*(b^2)-q*(4))^2-b^4*((1)+(b-1))^2 = 0
    linear_combination ((b^2)-(4))^2 * hq
  · change ((b^2)-(4-3*b^2))^2+(q*(b^2)-q*(4-b^2))^2-b^4*((1)+(1))^2 = 4*(b^2-2)*b^4
    linear_combination ((b^2)-(4-b^2))^2 * hq
  · change ((b^2)-(-b^2))^2+(q*(b^2)-q*(-b^2))^2-b^4*((1)+(1))^2 = 4*(b-1)*(b+1)*b^4
    linear_combination ((b^2)-(-b^2))^2 * hq
  · change ((b^2)-(b^2))^2+(q*(b^2)-q*(-b^2))^2-b^4*((1)+(1))^2 = 4*(b^2-2)*b^4
    linear_combination ((b^2)-(-b^2))^2 * hq
  · change ((2*(2-b^2))-(2*b^2))^2+(q*(4)-q*(0))^2-b^4*((b-1)+(b-1))^2 = 4*(b-1)*(4+4*b+b^2-b^3)*b^2
    linear_combination ((4)-(0))^2 * hq
  · change ((2*(2-b^2))-(b^2))^2+(q*(4)-q*(b^2))^2-b^4*((b-1)+(1))^2 = 0
    linear_combination ((4)-(b^2))^2 * hq
  · change ((2*(2-b^2))-(2*(2-b^2)))^2+(q*(4)-q*(4))^2-b^4*((b-1)+(b-1))^2 = -b^4*(2*(b-1))^2
    ring
  · change ((2*(2-b^2))-(4-3*b^2))^2+(q*(4)-q*(4-b^2))^2-b^4*((b-1)+(1))^2 = 0
    linear_combination ((4)-(4-b^2))^2 * hq
  · change ((2*(2-b^2))-(-b^2))^2+(q*(4)-q*(-b^2))^2-b^4*((b-1)+(1))^2 = 8*b^4
    linear_combination ((4)-(-b^2))^2 * hq
  · change ((2*(2-b^2))-(b^2))^2+(q*(4)-q*(-b^2))^2-b^4*((b-1)+(1))^2 = 16*(b-1)*(b+1)*b^2
    linear_combination ((4)-(-b^2))^2 * hq
  · change ((4-3*b^2)-(2*b^2))^2+(q*(4-b^2)-q*(0))^2-b^4*((1)+(b-1))^2 = 16*(b-1)*(b+1)*b^2
    linear_combination ((4-b^2)-(0))^2 * hq
  · change ((4-3*b^2)-(b^2))^2+(q*(4-b^2)-q*(b^2))^2-b^4*((1)+(1))^2 = 4*(b^2-2)*b^4
    linear_combination ((4-b^2)-(b^2))^2 * hq
  · change ((4-3*b^2)-(2*(2-b^2)))^2+(q*(4-b^2)-q*(4))^2-b^4*((1)+(b-1))^2 = 0
    linear_combination ((4-b^2)-(4))^2 * hq
  · change ((4-3*b^2)-(4-3*b^2))^2+(q*(4-b^2)-q*(4-b^2))^2-b^4*((1)+(1))^2 = -b^4*(2*(1))^2
    ring
  · change ((4-3*b^2)-(-b^2))^2+(q*(4-b^2)-q*(-b^2))^2-b^4*((1)+(1))^2 = 0
    linear_combination ((4-b^2)-(-b^2))^2 * hq
  · change ((4-3*b^2)-(b^2))^2+(q*(4-b^2)-q*(-b^2))^2-b^4*((1)+(1))^2 = 4*(3*b^2-4)*b^2
    linear_combination ((4-b^2)-(-b^2))^2 * hq
  · change ((-b^2)-(2*b^2))^2+(q*(-b^2)-q*(0))^2-b^4*((1)+(b-1))^2 = 8*b^4
    linear_combination ((-b^2)-(0))^2 * hq
  · change ((-b^2)-(b^2))^2+(q*(-b^2)-q*(b^2))^2-b^4*((1)+(1))^2 = 4*(b-1)*(b+1)*b^4
    linear_combination ((-b^2)-(b^2))^2 * hq
  · change ((-b^2)-(2*(2-b^2)))^2+(q*(-b^2)-q*(4))^2-b^4*((1)+(b-1))^2 = 8*b^4
    linear_combination ((-b^2)-(4))^2 * hq
  · change ((-b^2)-(4-3*b^2))^2+(q*(-b^2)-q*(4-b^2))^2-b^4*((1)+(1))^2 = 0
    linear_combination ((-b^2)-(4-b^2))^2 * hq
  · change ((-b^2)-(-b^2))^2+(q*(-b^2)-q*(-b^2))^2-b^4*((1)+(1))^2 = -b^4*(2*(1))^2
    ring
  · change ((-b^2)-(b^2))^2+(q*(-b^2)-q*(-b^2))^2-b^4*((1)+(1))^2 = 0
    linear_combination ((-b^2)-(-b^2))^2 * hq
  · change ((b^2)-(2*b^2))^2+(q*(-b^2)-q*(0))^2-b^4*((1)+(b-1))^2 = 0
    linear_combination ((-b^2)-(0))^2 * hq
  · change ((b^2)-(b^2))^2+(q*(-b^2)-q*(b^2))^2-b^4*((1)+(1))^2 = 4*(b^2-2)*b^4
    linear_combination ((-b^2)-(b^2))^2 * hq
  · change ((b^2)-(2*(2-b^2)))^2+(q*(-b^2)-q*(4))^2-b^4*((1)+(b-1))^2 = 16*(b-1)*(b+1)*b^2
    linear_combination ((-b^2)-(4))^2 * hq
  · change ((b^2)-(4-3*b^2))^2+(q*(-b^2)-q*(4-b^2))^2-b^4*((1)+(1))^2 = 4*(3*b^2-4)*b^2
    linear_combination ((-b^2)-(4-b^2))^2 * hq
  · change ((b^2)-(-b^2))^2+(q*(-b^2)-q*(-b^2))^2-b^4*((1)+(1))^2 = 0
    linear_combination ((-b^2)-(-b^2))^2 * hq
  · change ((b^2)-(b^2))^2+(q*(-b^2)-q*(-b^2))^2-b^4*((1)+(1))^2 = -b^4*(2*(1))^2
    ring

theorem scaledSlack_nonneg (b q : K) (hb : 2≤b) (hb' : b≤5/2)
    (hq : q*q=b*b-1) (i j : Fin 6) (hne : i≠j) :
    0≤ scaledSlack b q i j := by
  have hb0 : 0<b := by linarith
  have h1 : 0<b-1 := by linarith
  have h2 : 0<b+1 := by linarith
  have hbSq : 4≤b*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0≤b+2 by linarith)]
  have h3 : 0<b^2-2 := by nlinarith
  have h4 : 0<3*b^2-4 := by nlinarith
  have hcap : b*b*(b-1)≤ (5/2:K)*(5/2)*(3/2) := by
    have hh : b*b≤(5/2:K)*(5/2) :=
      mul_le_mul hb' hb' hb0.le (by positivity)
    exact mul_le_mul hh (show b-1≤(3/2:K) by linarith) h1.le (by positivity)
  have hpoly : 0<4+4*b+b^2-b^3 := by nlinarith
  rw [scaledSlack_eq b q hq]
  fin_cases i <;> fin_cases j <;>
    norm_num at hne <;> norm_num [expectedSlack] <;> positivity

def CyclicNeighbor (i j : Fin 6) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨ (i=0 ∧ j=5) ∨ (i=5 ∧ j=0)

theorem scaledSlack_zero_neighbor (b q : K) (hq : q*q=b*b-1)
    (i j : Fin 6) (h : CyclicNeighbor i j) :
    scaledSlack b q i j = 0 := by
  rw [scaledSlack_eq b q hq]
  fin_cases i <;> fin_cases j <;>
    norm_num [CyclicNeighbor] at h <;> norm_num [expectedSlack]

theorem scaledSlack_positive_non_neighbor (b q : K) (hb : 2≤b) (hb' : b≤5/2)
    (hq : q*q=b*b-1) (i j : Fin 6) (hne : i≠j) (h : ¬CyclicNeighbor i j) :
    0 < scaledSlack b q i j := by
  have hb0 : 0<b := by linarith
  have h1 : 0<b-1 := by linarith
  have h2 : 0<b+1 := by linarith
  have hbSq : 4≤b*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0≤b+2 by linarith)]
  have h3 : 0<b^2-2 := by nlinarith
  have h4 : 0<3*b^2-4 := by nlinarith
  have hcap : b*b*(b-1)≤ (5/2:K)*(5/2)*(3/2) := by
    have hh : b*b≤(5/2:K)*(5/2) :=
      mul_le_mul hb' hb' hb0.le (by positivity)
    exact mul_le_mul hh (show b-1≤(3/2:K) by linarith) h1.le (by positivity)
  have hpoly : 0<4+4*b+b^2-b^3 := by nlinarith
  rw [scaledSlack_eq b q hq]
  fin_cases i <;> fin_cases j <;>
    norm_num at hne <;> norm_num [CyclicNeighbor] at h <;>
    norm_num [expectedSlack] <;> positivity

theorem scaledNorm (b q : K) (hq : q*q=b*b-1) (i : Fin 6) :
    sqDist (scaledPoint b q i) (0,0) =
      b^4*((b+1)-diskRadius b i)^2 := by
  fin_cases i
  · change ((2*b^2)-0)^2+(q*(0)-0)^2 = b^4*(b+1-(b-1))^2
    linear_combination (0)^2 * hq
  · change ((b^2)-0)^2+(q*(b^2)-0)^2 = b^4*(b+1-(1))^2
    linear_combination (b^2)^2 * hq
  · change ((2*(2-b^2))-0)^2+(q*(4)-0)^2 = b^4*(b+1-(b-1))^2
    linear_combination (4)^2 * hq
  · change ((4-3*b^2)-0)^2+(q*(4-b^2)-0)^2 = b^4*(b+1-(1))^2
    linear_combination (4-b^2)^2 * hq
  · change ((-b^2)-0)^2+(q*(-b^2)-0)^2 = b^4*(b+1-(1))^2
    linear_combination (-b^2)^2 * hq
  · change ((b^2)-0)^2+(q*(-b^2)-0)^2 = b^4*(b+1-(1))^2
    linear_combination (-b^2)^2 * hq

/-- Actual disk center, not a surrogate scalar model. -/
def alternativePoint (b q : K) (i : Fin 6) : K × K :=
  ((scaledPoint b q i).1/b^2,(scaledPoint b q i).2/b^2)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem actual_sqDist (b q : K) (hb : b≠0) (i j : Fin 6) :
    b^4*sqDist (alternativePoint b q i) (alternativePoint b q j) =
      sqDist (scaledPoint b q i) (scaledPoint b q j) := by
  unfold sqDist alternativePoint
  field_simp

theorem alternative_nonoverlap (b q : K) (hb : 2≤b) (hb' : b≤5/2)
    (hq : q*q=b*b-1) (i j : Fin 6) (hne : i≠j) :
    (diskRadius b i+diskRadius b j)^2 ≤
      sqDist (alternativePoint b q i) (alternativePoint b q j) := by
  have hb0 : 0<b := by linarith
  have hs := scaledSlack_nonneg b q hb hb' hq i j hne
  unfold scaledSlack at hs
  rw [←actual_sqDist b q hb0.ne' i j] at hs
  have hpow : 0<b^4 := by positivity
  by_contra hh
  have hlt := lt_of_not_ge hh
  have hm := mul_lt_mul_of_pos_left hlt hpow
  linarith

theorem alternative_container_tangent (b q : K) (hb : 2≤b)
    (hq : q*q=b*b-1) (i : Fin 6) :
    sqDist (alternativePoint b q i) (0,0) =
      ((b+1)-diskRadius b i)^2 := by
  have hb0 : 0<b := by linarith
  have hpow : b^4≠0 := pow_ne_zero 4 hb0.ne'
  have hh : b^4*sqDist (alternativePoint b q i) (0,0) =
        sqDist (scaledPoint b q i) (0,0) := by
    unfold sqDist alternativePoint
    field_simp
    all_goals ring
  rw [scaledNorm b q hq i] at hh
  exact mul_left_cancel₀ hpow hh

/-- Exact derivative coefficients via the nine contact-length Jacobian. -/
theorem contact_gradient (s w0 w1 w2 w3 w4 w5 : K) :
    (1-1/s)*((w1+w2)+(w2+w3)+(w3+w4)+(w4+w5)) +
    (2/s)*((w0+w1)+(w0+w5)) +
    (1/s)*((w0+w2)+(w0+w3)+(w0+w4))
    = (7/s)*w0+(1+1/s)*(w1+w5)+(2-1/s)*(w2+w3+w4) := by ring

theorem middle_derivative_strict (s p : K)
    (hs : 0<s) (hsq : s*s=3) (hp : 0<p) (hp4 : p<4) :
    2-1/s < 1+1/s ∧ 2-1/s < 7/s ∧
    2-1/s+p/3 < 1+1/s+p/2 ∧ 2-1/s+p/3 < 7/s := by
  have hs2 : s<2 := by
    by_contra hh
    have h : 2≤s := le_of_not_gt hh
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤s+2 by linarith)]
  have hinv : 1/2 < 1/s := by
    apply (lt_div_iff₀ hs).2
    linarith
  have he : 7/s = 7*(1/s) := by ring
  rw [he]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem quadratic_signs (s : K) (hs : 0<s) (hsq : s*s=3) :
    0 < 1/2-1/(6*s) ∧ -1/2-7/(6*s) < 0 := by
  have hs1 : 1<s := by
    by_contra hh
    have h : s≤1 := le_of_not_gt hh
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1+s by linarith)]
  have hden : 0<6*s := by positivity
  have h : 1/(6*s) < 1/6 := by
    apply (div_lt_iff₀ hden).2
    linarith
  have h' : 0<7/(6*s) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The limiting support-disk center constraints are inconsistent.
The radial directions n2=(1/2,s/2), n3=(-1/2,s/2), and
the sum derivative (2,0) are actual fan coordinates. -/
theorem container_limit_impossible (s u v : K)
    (hlarge2 : (u+s*v)/2=1) (hlarge3 : 1≤(-u+s*v)/2)
    (hsum : u*u+v*v≤2*u) : False := by
  have hu : u≤0 := by linarith
  have hzero : u*u+v*v≤0 := by linarith
  have hu0 : u=0 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg v]
  have hv0 : v=0 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg u]
  simp [hu0,hv0] at hlarge2

#print axioms scaledSlack_eq
#print axioms scaledSlack_nonneg
#print axioms scaledSlack_zero_neighbor
#print axioms scaledSlack_positive_non_neighbor
#print axioms scaledNorm
#print axioms actual_sqDist
#print axioms alternative_nonoverlap
#print axioms alternative_container_tangent
#print axioms contact_gradient
#print axioms middle_derivative_strict
#print axioms quadratic_signs
#print axioms container_limit_impossible
end D5.S3.Combinatorics.Geometry.ConvexPacking.NearEqualDiskObjectiveSeparation
