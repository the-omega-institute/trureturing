/- GID: D5/S3/Algebra/QuadraticFieldCriterion
   generality: G
   mirror-B: D5/B/S3/Algebra/QuadraticFieldCriterion
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The algebra generated over the rational numbers by a root of t² = b t + c is a field exactly when b² + 4 c is not the square of a rational number. -/

module
prelude
public import OmegaMath.Algebra.QuadraticExt.FieldCriterion
public import OmegaMath.Arithmetic.Euclidean.SquareGap

/-! Quadratic algebras `p + q t` with `t² = b t + c`.

The theorems apply proofs from `Omega.QuadPoly` and `Omega.Arithmetic` of OmegaMath. An element is a
pair `(p, q)`, its conjugate is `(p + b q, -q)`, its trace is `2 p + b q` and its norm is
`p² + b p q - c q²`. Elements are compared coordinate by coordinate. The discriminant is `b² + 4 c`.
Rational numbers are exact finite ratios compared by value.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.QuadraticFieldCriterion

open Omega.QuadPoly (discriminant norm trace)

/-- Over every commutative ring, four times the norm of `p + q t` is
`(2 p + b q)² - (b² + 4 c) q²`. -/
theorem four_mul_norm {A : Type} {relation : A → A → Prop} {b c : A}
    (r : Omega.CommRingOps A relation) (law : r.Laws) (z : Omega.QuadPoly A b c) :
    r.eqv (r.mul (r.square r.two) (norm r z))
      (r.sub (r.square (trace r z)) (r.mul (discriminant r b c) (r.square z.linear))) :=
  Omega.QuadPoly.four_mul_norm r law z

/-- For rational `b` and `c`, every nonzero element has nonzero norm exactly when the discriminant
is not the square of a rational number. -/
theorem norm_nonzero_iff_nonsquare (b c : Omega.FiniteRatio) :
    Omega.Iff
      (∀ z : Omega.QuadPoly Omega.FiniteRatio b c,
        Omega.Not (Omega.QuadPoly.Equivalent Omega.rationalRing z
          (Omega.QuadPoly.zero Omega.rationalRing)) →
        Omega.Not ((norm Omega.rationalRing z).Equivalent Omega.FiniteRatio.zero))
      (∀ s : Omega.FiniteRatio,
        Omega.Not (s.square.Equivalent (discriminant Omega.rationalRing b c))) :=
  Omega.QuadPoly.norm_ne_zero_iff_nonsquare

/-- For rational `b` and `c`, every nonzero element has a multiplicative inverse exactly when the
discriminant is not the square of a rational number. -/
theorem inverses_iff_nonsquare (b c : Omega.FiniteRatio) :
    Omega.Iff
      (∀ z : Omega.QuadPoly Omega.FiniteRatio b c,
        Omega.Not (Omega.QuadPoly.Equivalent Omega.rationalRing z
          (Omega.QuadPoly.zero Omega.rationalRing)) →
        Omega.Exists fun w : Omega.QuadPoly Omega.FiniteRatio b c =>
          Omega.QuadPoly.Equivalent Omega.rationalRing
            (Omega.QuadPoly.mul Omega.rationalRing z w)
            (Omega.QuadPoly.one Omega.rationalRing))
      (∀ s : Omega.FiniteRatio,
        Omega.Not (s.square.Equivalent (discriminant Omega.rationalRing b c))) :=
  Omega.QuadPoly.exists_inverse_iff_nonsquare

/-- A natural number strictly between two consecutive squares is not the square of a rational
number. For `k = 2` this covers the discriminants 5 and 8. -/
theorem between_squares_not_rational_square {n k : Omega.Nat} (low : Omega.Nat.lt (k.mul k) n)
    (high : Omega.Nat.lt n (k.succ.mul k.succ)) (s : Omega.FiniteRatio) :
    Omega.Not (s.square.Equivalent (Omega.FiniteRatio.ofInt (Omega.Int.ofNat n))) :=
  Omega.Arithmetic.not_rational_square low high s

end D5.S3.Algebra.QuadraticFieldCriterion
