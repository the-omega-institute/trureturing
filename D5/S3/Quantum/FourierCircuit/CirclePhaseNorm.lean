/- GID: D5/S3/Quantum/FourierCircuit/CirclePhaseNorm
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/CirclePhaseNorm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eliminate the three coupled orientation signs of selected cyclic overlap constraints. -/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Basic

namespace MUB.CirclePhase
 
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def residual (a b c d u v w x y z : R) : R :=
  (a + b*x*y + c*y*z + d*z*x)^2 + (u*x + v*y + w*z)^2

def coeff0 (a b c d u v w p q r : R) : R :=
  a^2 + b^2*p*q + c^2*q*r + d^2*r*p + u^2*p + v^2*q + w^2*r

def coeff01 (a b c d u v _w r : R) : R := 2*(a*b + c*d*r + u*v)
def coeff12 (a b c d _u v w p : R) : R := 2*(a*c + b*d*p + v*w)
def coeff20 (a b c d u _v w q : R) : R := 2*(a*d + b*c*q + w*u)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem residual_reduced (a b c d u v w x y z p q r : R)
    (hp : x^2=p) (hq : y^2=q) (hr : z^2=r) :
    residual a b c d u v w x y z =
      coeff0 a b c d u v w p q r +
      coeff01 a b c d u v w r*x*y +
      coeff12 a b c d u v w p*y*z +
      coeff20 a b c d u v w q*z*x := by
  rw [← hp, ← hq, ← hr]
  unfold residual coeff0 coeff01 coeff12 coeff20
  ring

def normPoly (a b c d p q r : R) : R :=
  let X := b^2*p*q
  let Y := c^2*q*r
  let Z := d^2*r*p
  a^4 - 2*a^2*(X+Y+Z) + 8*a*b*c*d*p*q*r +
    X^2+Y^2+Z^2-2*(X*Y+Y*Z+Z*X)

def signed (a b c d x y z : R) : R :=
  a + b*x*y + c*y*z + d*z*x

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem normPoly_factor (a b c d x y z p q r : R)
    (hp : x^2=p) (hq : y^2=q) (hr : z^2=r) :
    normPoly a b c d p q r =
      signed a b c d x y z * signed a b c d (-x) y z *
      signed a b c d x (-y) z * signed a b c d x y (-z) := by
  rw [← hp, ← hq, ← hr]
  unfold normPoly signed
  ring

theorem normPoly_zero_iff (a b c d x y z p q r : R)
    (hp : x^2=p) (hq : y^2=q) (hr : z^2=r) :
    normPoly a b c d p q r = 0 ↔
      signed a b c d x y z = 0 ∨ signed a b c d (-x) y z = 0 ∨
      signed a b c d x (-y) z = 0 ∨ signed a b c d x y (-z) = 0 := by
  rw [normPoly_factor a b c d x y z p q r hp hq hr]
  simp only [mul_eq_zero, or_assoc]

theorem residual_zero_iff (a b c d u v w x y z : R) :
    residual a b c d u v w x y z = 0 ↔
      (a + b*x*y + c*y*z + d*z*x = 0 ∧ u*x + v*y + w*z = 0) := by
  unfold residual
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (a + b*x*y + c*y*z + d*z*x),
      sq_nonneg (u*x+v*y+w*z)]
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    norm_num

theorem sum3_zero_iff (x y z : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x + y + z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro h
    constructor
    · linarith
    · constructor <;> linarith
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- One overlap row: determinant/phase tests retain both the real and imaginary DFT parts. -/
theorem dft_split (m n o f g h x y z : R) :
    ((m*n + n*o + o*m) + f*g*x*y + g*h*y*z + h*f*z*x =
      (m*n+f*x*(g*y)) + (n*o+g*y*(h*z)) + (o*m+h*z*(f*x))) ∧
    ((f*(n-o))*x + (g*(o-m))*y + (h*(m-n))*z =
      (f*x*n-m*(g*y)) + (g*y*o-n*(h*z)) + (h*z*m-o*(f*x))) := by
  constructor <;> ring

structure DftRow (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  u : R
  v : R
  w : R

def DftRow.err (E : DftRow R) (x y z : R) : R :=
  residual E.a E.b E.c E.d E.u E.v E.w x y z

def DftRow.valid (E : DftRow R) (x y z : R) : Prop :=
  E.a + E.b*x*y + E.c*y*z + E.d*z*x = 0 ∧ E.u*x + E.v*y + E.w*z = 0

def DftRow.A (E : DftRow R) (p q r : R) := coeff0 E.a E.b E.c E.d E.u E.v E.w p q r
def DftRow.B (E : DftRow R) (r : R) := coeff01 E.a E.b E.c E.d E.u E.v E.w r
def DftRow.C (E : DftRow R) (p : R) := coeff12 E.a E.b E.c E.d E.u E.v E.w p
def DftRow.D (E : DftRow R) (q : R) := coeff20 E.a E.b E.c E.d E.u E.v E.w q

def threeRows (E F G : DftRow R) (x y z : R) : Prop :=
  E.valid x y z ∧ F.valid x y z ∧ G.valid x y z

theorem threeRows_iff_signed_zero (E F G : DftRow R) (x y z p q r : R)
    (hp : x^2=p) (hq : y^2=q) (hr : z^2=r) :
    signed (E.A p q r+F.A p q r+G.A p q r) (E.B r+F.B r+G.B r)
      (E.C p+F.C p+G.C p) (E.D q+F.D q+G.D q) x y z = 0 ↔
    threeRows E F G x y z := by
  have reduction (H : DftRow R) :
      H.err x y z = H.A p q r + H.B r*x*y + H.C p*y*z + H.D q*z*x :=
    residual_reduced _ _ _ _ _ _ _ x y z p q r hp hq hr
  have energy :
      signed (E.A p q r+F.A p q r+G.A p q r) (E.B r+F.B r+G.B r)
      (E.C p+F.C p+G.C p) (E.D q+F.D q+G.D q) x y z =
      E.err x y z + F.err x y z + G.err x y z := by
    rw [reduction E, reduction F, reduction G]
    unfold signed
    ring
  have nonneg (H : DftRow R) : 0 ≤ H.err x y z :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have valid (H : DftRow R) : H.err x y z = 0 ↔ H.valid x y z :=
    residual_zero_iff _ _ _ _ _ _ _ x y z
  rw [energy, sum3_zero_iff _ _ _ (nonneg E) (nonneg F) (nonneg G),
    valid E, valid F, valid G]
  rfl

/-- All three complex DFT residuals vanish in one common orientation exactly when the
    polynomial over the squared scales vanishes. Zero scales are allowed. -/
theorem threeRows_phase_elimination (E F G : DftRow R) (x y z p q r : R)
    (hp : x^2=p) (hq : y^2=q) (hr : z^2=r) :
    normPoly (E.A p q r+F.A p q r+G.A p q r) (E.B r+F.B r+G.B r)
      (E.C p+F.C p+G.C p) (E.D q+F.D q+G.D q) p q r = 0 ↔
    threeRows E F G x y z ∨ threeRows E F G (-x) y z ∨
      threeRows E F G x (-y) z ∨ threeRows E F G x y (-z) := by
  rw [normPoly_zero_iff _ _ _ _ x y z p q r hp hq hr,
    threeRows_iff_signed_zero E F G x y z p q r hp hq hr,
    threeRows_iff_signed_zero E F G (-x) y z p q r (by simpa [neg_sq] using hp) hq hr,
    threeRows_iff_signed_zero E F G x (-y) z p q r hp (by simpa [neg_sq] using hq) hr,
    threeRows_iff_signed_zero E F G x y (-z) p q r hp hq (by simpa [neg_sq] using hr)]

#print axioms threeRows_phase_elimination

#print axioms residual_reduced
#print axioms normPoly_zero_iff
#print axioms residual_zero_iff
#print axioms sum3_zero_iff
#print axioms dft_split

end MUB.CirclePhase
