/- GID: D5/S3/Factorization/PrimeExponents/RatioProductFormula
   generality: G
   mirror-B: D5/B/S3/Factorization/PrimeExponents/RatioProductFormula
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: For a nonzero rational number the absolute value times the p-adic sizes at all primes is one, and only finitely many sizes differ from one. -/

module
prelude
public import OmegaMath.Arithmetic.Factorization.ProductFormula

/-! The product formula for rational numbers, stated with exact fractions.

A ratio is a fraction with an integer numerator and a positive denominator, reduced or not, and
`Equivalent` compares the values. `ratioValuation p x` is the exponent of the prime `p` in the
numerator minus its exponent in the denominator, and `padicNorm p x` is the p-adic size, the ratio
`p` raised to minus this exponent. The product over all primes is a product over a finite list,
because the size is one at every other prime. The theorems apply proofs from `Omega.Arithmetic` of
OmegaMath.
-/

public section

namespace D5.S3.Factorization.PrimeExponents.RatioProductFormula

open Omega (FiniteRatio)
open Omega.Arithmetic (IsPrime NatList ratioValuation padicNorm ratioProd)

/-- At a prime `p` the p-adic size of a nonzero ratio is `p` raised to minus the exponent of `p`.
The size depends only on the value of the ratio, and the size of a product is the product of the
sizes. The last two statements include the ratio zero. -/
theorem padic_size_laws {p : Omega.Nat} (prime : IsPrime p) :
    Omega.And
      (∀ x : FiniteRatio, Omega.Not (FiniteRatio.Equivalent x FiniteRatio.zero) →
        Omega.Eq (padicNorm p x) ((FiniteRatio.ofNat p).zpow (ratioValuation p x).neg))
      (Omega.And
        (∀ x y : FiniteRatio, FiniteRatio.Equivalent x y →
          Omega.Eq (padicNorm p x) (padicNorm p y))
        (∀ x y : FiniteRatio, FiniteRatio.Equivalent (padicNorm p (x.mul y))
          ((padicNorm p x).mul (padicNorm p y)))) :=
  Omega.And.intro (fun _ nonzero => Omega.Arithmetic.padicNorm_eq_zpow p nonzero)
    (Omega.And.intro (fun _ _ same => Omega.Arithmetic.padicNorm_congr prime same)
      (Omega.Arithmetic.padicNorm_mul prime))

/-- For a nonzero ratio the primes at which its p-adic size is not one form a finite list without
repetitions. -/
theorem finitely_many_sizes_differ_from_one {x : FiniteRatio}
    (nonzero : Omega.Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    Omega.Exists (fun s : NatList => Omega.And (NatList.Distinct s)
      (∀ p, Omega.Iff (NatList.Mem p s) (Omega.And (IsPrime p)
        (Omega.Not (FiniteRatio.Equivalent (padicNorm p x) FiniteRatio.one))))) :=
  Omega.Arithmetic.rational_padic_norm_finite_support nonzero

/-- The product formula with its exact range. For a nonzero ratio and a list of different primes,
the absolute value times the product of the p-adic sizes over the list is one exactly when the list
contains every prime at which the size is not one. -/
theorem product_is_one_iff_list_covers {x : FiniteRatio}
    (nonzero : Omega.Not (FiniteRatio.Equivalent x FiniteRatio.zero)) {s : NatList}
    (primes : ∀ p, NatList.Mem p s → IsPrime p) (distinct : NatList.Distinct s) :
    Omega.Iff
      (FiniteRatio.Equivalent (x.abs.mul (ratioProd (fun p => padicNorm p x) s))
        FiniteRatio.one)
      (∀ p, IsPrime p → Omega.Not (FiniteRatio.Equivalent (padicNorm p x) FiniteRatio.one) →
        NatList.Mem p s) :=
  Omega.Arithmetic.rational_padic_product_formula_iff nonzero primes distinct

end D5.S3.Factorization.PrimeExponents.RatioProductFormula
