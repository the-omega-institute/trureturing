/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness
   mirror-E: none(waiver:opposition-color-disphenoid-slice)
   anchors: []
   utility: none
   digest: Exact polynomial certificates for nonregular antipodal hyperideal stiffness.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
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
