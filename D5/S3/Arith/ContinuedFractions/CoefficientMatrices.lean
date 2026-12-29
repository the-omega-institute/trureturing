/- GID: D5/S3/Arith/ContinuedFractions/CoefficientMatrices
   generality: G
   mirror-B: D5/B/S3/Arith/ContinuedFractions/CoefficientMatrices
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Continuants with integer coefficients are products of two by two integer matrices. -/

module
prelude
public import OmegaMath.Arithmetic.ContinuedFraction.MatrixProduct

/-! Euler-Wallis continuants as products of the matrices with rows `a, 1` and `1, 0`.

All coefficients are integers of any sign. A matrix `⟨a, b, c, d⟩` has rows `a, b` and `c, d`. The
theorems apply proofs from `Omega.Arithmetic.ContinuedFraction` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.ContinuedFractions.CoefficientMatrices

open Omega Omega.Arithmetic Omega.Arithmetic.ContinuedFraction

/-- Let `p` and `q` satisfy `x(n+2) = a(n) x(n+1) + x(n)` with `p(0) = 0, p(1) = 1` and
`q(0) = 1, q(1) = 0`; these are the Euler-Wallis sequences with indices raised by two. Then the
product of the matrices of `a(0), …, a(n-1)` has rows `p(n+1), p(n)` and `q(n+1), q(n)`, and its
determinant is `(-1)^n`. -/
theorem prefix_product {a p q : Omega.Nat → Omega.Int}
    (p0 : Omega.Eq (p Omega.Nat.zero) Omega.Int.zero)
    (p1 : Omega.Eq (p Omega.Nat.one) Omega.Int.one)
    (q0 : Omega.Eq (q Omega.Nat.zero) Omega.Int.one)
    (q1 : Omega.Eq (q Omega.Nat.one) Omega.Int.zero)
    (hp : ∀ n : Omega.Nat, Omega.Eq (p n.succ.succ) (((a n).mul (p n.succ)).add (p n)))
    (hq : ∀ n : Omega.Nat, Omega.Eq (q n.succ.succ) (((a n).mul (q n.succ)).add (q n)))
    (n : Omega.Nat) :
    Omega.And (Omega.Eq (prefixProduct a n) ⟨p n.succ, p n, q n.succ, q n⟩)
      (Omega.Eq (prefixProduct a n).det (alternatingSign n)) :=
  Omega.And.intro (prefixProduct_eq a p q p0 p1 q0 q1 hp hq n) (prefixProduct_det a n)

/-- For a list of integer coefficients, the last two continuants are the entries of the product of
the coefficient matrices, and their determinant is `(-1)` to the length of the list. -/
theorem list_product (coeffs : Omega.List Omega.Int) :
    Omega.And (Omega.Eq (continuants coeffs) (matrixProduct coeffs))
      (Omega.Eq (continuants coeffs).det (alternatingSign coeffs.length)) :=
  Omega.And.intro (continuants_eq_matrixProduct coeffs) (continuants_det coeffs)

/-- The last numerator and denominator of a list of integer coefficients are coprime. -/
theorem list_coprime (coeffs : Omega.List Omega.Int) :
    Omega.Eq (Omega.Arithmetic.gcd (continuants coeffs).a.natAbs (continuants coeffs).c.natAbs)
      Omega.Nat.one :=
  continuants_coprime coeffs

end D5.S3.Arith.ContinuedFractions.CoefficientMatrices
