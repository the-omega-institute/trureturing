/- GID: D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Second-order jets over any commutative ring form a commutative ring in which a jet is invertible exactly when its constant coefficient is, with explicit formulas for inverses and quotients. -/

module
prelude
public import OmegaMath.Algebra.Jet2.Instances

/-! Second-order jets `a₀ + a₁η + a₂η²` with `η³ = 0` over an arbitrary commutative ring.

A commutative ring is given by its operations `r` and a congruence relation `r.eqv` that plays the
part of equality and up to which the laws hold. For the integers this relation is equality, and for
exact finite ratios it is equality of value. Two jets are equal when their three coefficients are
equal in the coefficient ring. The coefficient ring need not be a field, need not be ordered and
may have zero divisors.

The theorems apply proofs from `Omega.RingJet2` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing

open Omega

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}

/-- The second-order jets over a commutative ring, with coefficientwise sums and with the product
of polynomials in `η` cut off from `η³` on, satisfy all laws of a commutative ring. The cube of the
increment `η` is zero, and every jet with coefficients `a₀`, `a₁`, `a₂` is `a₀ + a₁η + a₂η²`. Two
constants are equal as jets exactly when they are equal in the coefficient ring. -/
theorem jet_ring_laws (law : r.Laws) :
    Omega.And (RingJet2.ring r).Laws
      (Omega.And
        (RingJet2.Equivalent r
          (RingJet2.mul r (RingJet2.mul r (RingJet2.eta r) (RingJet2.eta r)) (RingJet2.eta r))
          (RingJet2.const r r.zero))
        (Omega.And
          (∀ a : RingJet2 A,
            RingJet2.Equivalent r a
              (RingJet2.add r
                (RingJet2.add r (RingJet2.const r a.j0)
                  (RingJet2.mul r (RingJet2.const r a.j1) (RingJet2.eta r)))
                (RingJet2.mul r (RingJet2.const r a.j2)
                  (RingJet2.mul r (RingJet2.eta r) (RingJet2.eta r)))))
          (∀ c d : A,
            Omega.Iff (RingJet2.Equivalent r (RingJet2.const r c) (RingJet2.const r d))
              (r.eqv c d)))) :=
  Omega.And.intro (RingJet2.ringLaws law)
    (Omega.And.intro (RingJet2.eta_cube law)
      (Omega.And.intro (RingJet2.eq_const_add_eta law)
        (fun _ _ => RingJet2.const_equivalent_iff law)))

/-- A jet `b` is invertible exactly when its constant coefficient is invertible in the coefficient
ring. A jet `c` is an inverse of `b` exactly when its constant coefficient `u` is an inverse of the
constant coefficient of `b` and `c` is `u - u²b₁η + (u³b₁² - u²b₂)η²`. Any two inverses of `b`
are equal. -/
theorem jet_inverse_criterion (law : r.Laws) (b : RingJet2 A) :
    Omega.And
      (Omega.Iff
        (Omega.Exists (fun c : RingJet2 A =>
          RingJet2.Equivalent r (RingJet2.mul r b c) (RingJet2.const r r.one)))
        (Omega.Exists (fun u : A => r.eqv (r.mul b.j0 u) r.one)))
      (Omega.And
        (∀ c : RingJet2 A,
          Omega.Iff (RingJet2.Equivalent r (RingJet2.mul r b c) (RingJet2.const r r.one))
            (Omega.And (r.eqv (r.mul b.j0 c.j0) r.one)
              (RingJet2.Equivalent r c (RingJet2.inv r c.j0 b))))
        (∀ c d : RingJet2 A, RingJet2.Equivalent r (RingJet2.mul r b c) (RingJet2.const r r.one) →
          RingJet2.Equivalent r (RingJet2.mul r b d) (RingJet2.const r r.one) →
            RingJet2.Equivalent r c d)) :=
  Omega.And.intro (RingJet2.exists_inverse_iff law b)
    (Omega.And.intro (RingJet2.mul_equivalent_one_iff law b)
      (fun _ _ => RingJet2.inverse_unique law))

/-- Let `u` be an inverse of the constant coefficient of `b`. Then `f` solves `b f = a` exactly when
`f₀ = u a₀`, `f₁ = u (a₁ - f₀b₁)` and `f₂ = u (a₂ - f₁b₁ - f₀b₂)`. -/
theorem jet_quotient_iff (law : r.Laws) {b : RingJet2 A} {u : A}
    (inverse : r.eqv (r.mul b.j0 u) r.one) (a f : RingJet2 A) :
    Omega.Iff (RingJet2.Equivalent r (RingJet2.mul r b f) a)
      (RingJet2.Equivalent r f (RingJet2.quotient r u a b)) :=
  RingJet2.mul_equivalent_iff law inverse a f

/-- Two quotients `a / b` and `c / d` of jets with invertible denominators are equal exactly when
`a d = c b`. Hence a quotient does not depend on the numerator and denominator chosen for it. -/
theorem jet_quotient_eq_iff (law : r.Laws) {b d : RingJet2 A} {u v : A}
    (inverse : r.eqv (r.mul b.j0 u) r.one) (inverse' : r.eqv (r.mul d.j0 v) r.one)
    (a c : RingJet2 A) :
    Omega.Iff
      (RingJet2.Equivalent r (RingJet2.quotient r u a b) (RingJet2.quotient r v c d))
      (RingJet2.Equivalent r (RingJet2.mul r a d) (RingJet2.mul r c b)) :=
  RingJet2.quotient_equivalent_iff law inverse inverse' a c

/-- A jet with integer coefficients is invertible exactly when its constant coefficient is one or
minus one. In particular `2 + η` has no inverse, although its constant coefficient is not zero. -/
theorem integer_jet_inverse_iff (b : RingJet2 Omega.Int) :
    Omega.Iff
      (Omega.Exists (fun c : RingJet2 Omega.Int =>
        RingJet2.Equivalent intRing (RingJet2.mul intRing b c)
          (RingJet2.const intRing intRing.one)))
      (Omega.Or (Omega.Eq b.j0 intRing.one) (Omega.Eq b.j0 (intRing.neg intRing.one))) :=
  RingJet2.exists_inverse_int_iff b

/-- A jet with rational coefficients is invertible exactly when its constant coefficient is not
zero, and its only inverse is given by the inverse formula at the reciprocal of that
coefficient. -/
theorem rational_jet_inverse_iff (b c : RingJet2 FiniteRatio) :
    Omega.Iff
      (RingJet2.Equivalent rationalRing (RingJet2.mul rationalRing b c)
        (RingJet2.const rationalRing FiniteRatio.one))
      (Omega.And (Omega.Not (FiniteRatio.Equivalent b.j0 FiniteRatio.zero))
        (RingJet2.Equivalent rationalRing c (RingJet2.inv rationalRing b.j0.inv b))) :=
  RingJet2.mul_equivalent_one_ratio_iff b c

end D5.S3.Algebra.CommutativeAlgebra.SecondOrderJetRing
