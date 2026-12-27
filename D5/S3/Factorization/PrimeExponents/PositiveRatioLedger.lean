/- GID: D5/S3/Factorization/PrimeExponents/PositiveRatioLedger
   generality: G
   mirror-B: D5/B/S3/Factorization/PrimeExponents/PositiveRatioLedger
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Finitely supported integer exponents at the primes form a group isomorphic to the positive rational numbers; integrality and denominators are read off the exponents. -/

module
prelude
public import OmegaMath.Arithmetic.Factorization.SignedLedger

/-! Ledgers of integer exponents at the primes and the positive rational numbers.

A ledger gives every prime an integer exponent that is zero from some bound on. Two ledgers are
equal when they agree at every prime, and they are added prime by prime. The value of a ledger is
the product of the prime powers with its exponents. Positive ratios are compared by value. The
theorems apply proofs from `Omega.Arithmetic` of OmegaMath.
-/

public section

namespace D5.S3.Factorization.PrimeExponents.PositiveRatioLedger

open Omega (FiniteRatio)
open Omega.Arithmetic (IsPrime NatList PrimeLedger valuation ratioValuation primePowerProduct
  primeTest primesBelow allPrime_primesBelow distinct_listBelow mem_primesBelow_iff le_or_lt)

/-- The ledgers with addition and the positive ratios with multiplication are groups, and the value
is an isomorphism from the first to the second. Its inverse records the exponents of a ratio. -/
theorem value_is_group_isomorphism :
    Omega.And PrimeLedger.group.Laws
      (Omega.And PrimeLedger.positiveRatioGroup.Laws
        (PrimeLedger.group.IsIso PrimeLedger.positiveRatioGroup
          (fun a => ⟨a.value, a.value_pos⟩) (fun x => PrimeLedger.ofRatio x.ratio))) :=
  Omega.And.intro PrimeLedger.group_laws
    (Omega.And.intro PrimeLedger.positiveRatioGroup_laws PrimeLedger.value_isomorphism)

/-- Ledgers are the integer functions on the primes with finite support. Every function that is zero
at all primes outside a finite list occurs, and for every ledger some finite list of different
primes contains every prime with nonzero exponent. The value of the ledger is the product of the
prime powers over any such list. -/
theorem ledgers_have_finite_support :
    Omega.And
      (∀ (e : Omega.Nat → Omega.Int) (s : NatList),
        (∀ p, IsPrime p → Omega.Not (Omega.Eq (e p) Omega.Int.zero) → NatList.Mem p s) →
          Omega.Exists (fun a : PrimeLedger => Omega.Eq a.exponent e))
      (∀ a : PrimeLedger, Omega.And
        (Omega.Exists (fun s : NatList => Omega.And (∀ p, NatList.Mem p s → IsPrime p)
          (Omega.And (NatList.Distinct s)
            (∀ p, IsPrime p → Omega.Not (Omega.Eq (a.exponent p) Omega.Int.zero) →
              NatList.Mem p s))))
        (∀ s : NatList, (∀ p, NatList.Mem p s → IsPrime p) → NatList.Distinct s →
          (∀ p, IsPrime p → Omega.Not (Omega.Eq (a.exponent p) Omega.Int.zero) →
            NatList.Mem p s) →
          FiniteRatio.Equivalent a.value (primePowerProduct a.exponent s))) :=
  Omega.And.intro PrimeLedger.exists_of_finite_support
    (fun a => Omega.And.intro
      (Omega.Exists.intro (primesBelow a.bound) (Omega.And.intro (allPrime_primesBelow a.bound)
        (Omega.And.intro (distinct_listBelow primeTest a.bound)
          (fun p prime nonzero => (mem_primesBelow_iff a.bound p).mpr (Omega.And.intro
            ((le_or_lt a.bound p).elim
              (fun h => Omega.False.elim (nonzero (a.vanishes p prime h))) (fun h => h))
            prime)))))
      (fun _ primes distinct cover => a.value_equivalent_product primes distinct cover))

/-- A positive ratio is a natural number exactly when no prime has a negative exponent in it. -/
theorem natural_iff_exponents_nonnegative {x : FiniteRatio}
    (positive : FiniteRatio.Lt FiniteRatio.zero x) :
    Omega.Iff
      (Omega.Exists (fun n : Omega.Nat => FiniteRatio.Equivalent x (FiniteRatio.ofNat n)))
      (∀ p, IsPrime p → Omega.Int.NonNeg (ratioValuation p x)) :=
  PrimeLedger.isNatural_iff_exponents_nonneg positive

/-- The guard of a fraction rule. Let `N` be positive and let `a / b` be a fraction of positive
numbers in lowest terms. Then `b` divides `N` exactly when `b` divides `N * a`, and exactly when at
every prime the exponent in `N` plus the exponent in `a` minus the exponent in `b` is not negative.
-/
theorem denominator_divides_iff_exponents_nonnegative {N a b : Omega.Nat}
    (positive : Omega.Nat.lt Omega.Nat.zero N) (numerator : Omega.Nat.lt Omega.Nat.zero a)
    (denominator : Omega.Nat.lt Omega.Nat.zero b)
    (reduced : Omega.Eq (Omega.Arithmetic.gcd a b) Omega.Nat.one) :
    Omega.And
      (Omega.Iff (Omega.Arithmetic.Dvd b N) (Omega.Arithmetic.Dvd b (N.mul a)))
      (Omega.Iff (Omega.Arithmetic.Dvd b N) (∀ p, IsPrime p →
        Omega.Int.NonNeg ((Omega.Int.ofNat (valuation p N)).add
          ((Omega.Int.ofNat (valuation p a)).sub (Omega.Int.ofNat (valuation p b)))))) :=
  Omega.Arithmetic.reduced_fraction_guard positive numerator denominator reduced

end D5.S3.Factorization.PrimeExponents.PositiveRatioLedger
