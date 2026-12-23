/- GID: D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation
   mirror-E: none(waiver:exact-cyclic-transport-algebra)
   anchors: []
   utility: none
   digest: Conjugate flip transport constrains the cyclic real parts and positive normalized Born profiles. -/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option linter.unusedSectionVars false
namespace D5.S3.Quantum.FourierCircuit.BargmannSquareClassIsolation
variable {K : Type*} [Field K] [CharZero K]
theorem evenFlipsForcePure (h j l a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (p : h*b+j*a = 0) (q : h*c+l*a = 0) (r : j*c+l*b = 0) :
    h = 0 ∧ j = 0 ∧ l = 0 := by
  have z : ((2 : K)*b*c)*h = 0 := by linear_combination c*p+b*q-a*r
  have hz := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc)
  rw [hz, zero_mul, zero_add] at p q
  exact ⟨hz,(mul_eq_zero.mp p).resolve_right ha,(mul_eq_zero.mp q).resolve_right ha⟩

def H (x y z : K) : K := (x*z-x*y-y*z)/2

theorem cyclicSum (x y z : K) : H x y z + H y z x + H z x y = -(x*y+y*z+z*x)/2 := by
  unfold H
  ring

theorem proportionalNormalizedBorn (x y z X Y Z a b : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hb : b ≠ 0)
    (sum : x+y+z = X+Y+Z) (hsum : X+Y+Z ≠ 0)
    (p : x*y*b = X*Y*a) (q : y*z*b = Y*Z*a) (r : z*x*b = Z*X*a) :
    x=X ∧ y=Y ∧ z=Z := by
  have hxz : x*Z = X*z := by
    have e : (y*b)*(x*Z-X*z) = 0 := by linear_combination Z*p-X*q
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hy hb))
  have hxy : x*Y = X*y := by
    have e : (z*b)*(x*Y-X*y) = 0 := by linear_combination Y*r-X*q
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hz hb))
  have hYZ : y*Z = Y*z := by
    have e : (x*b)*(y*Z-Y*z) = 0 := by linear_combination Z*p-Y*r
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hx hb))
  have ea : (X+Y+Z)*(x-X) = 0 := by
    linear_combination hxy+hxz+X*sum
  have ex := sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_left hsum)
  have eb : (X+Y+Z)*(y-Y) = 0 := by
    linear_combination -hxy+hYZ+Y*sum
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_left hsum)
  exact ⟨ex,ey,by linear_combination sum-ex-ey⟩

theorem cyclicPairEqualBorn (x y z X Y Z a b : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hb : b ≠ 0)
    (sum : x+y+z = X+Y+Z) (hsum : X+Y+Z ≠ 0)
    (p : H x y z*b + H X Y Z*a = 0)
    (q : H y z x*b + H Y Z X*a = 0)
    (r : H z x y*b + H Z X Y*a = 0) :
    x=X ∧ y=Y ∧ z=Z := by
  apply proportionalNormalizedBorn x y z X Y Z (-a) b hx hy hz hb sum hsum
  · unfold H at p q r
    linear_combination -r-p
  · unfold H at p q r
    linear_combination -p-q
  · unfold H at p q r
    linear_combination -q-r

end D5.S3.Quantum.FourierCircuit.BargmannSquareClassIsolation
