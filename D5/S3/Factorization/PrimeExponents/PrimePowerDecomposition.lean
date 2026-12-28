/- GID: D5/S3/Factorization/PrimeExponents/PrimePowerDecomposition
   generality: G
   mirror-B: D5/B/S3/Factorization/PrimeExponents/PrimePowerDecomposition
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Unique factorization of positive natural numbers, and the prime exponents that determine a number and its divisors. -/

module
prelude
public import OmegaMath.Arithmetic.Factorization.PrimeDivisors

/-! Unique factorization of natural numbers and the exponents of the primes.

`valuation p n` is the number of times the positive number `n` can be divided by `p` without
remainder. Lists of natural numbers may be empty, and the empty product is one. The theorems apply
proofs from `Omega.Arithmetic` of OmegaMath.
-/

public section

namespace D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition

open Omega.Arithmetic (IsPrime NatList valuation)

/-- Every positive number is the product of a finite list of primes, and every list of primes with
the same product is a rearrangement of this list. The number one is the empty product. -/
theorem prime_list_unique_up_to_order (n : Omega.Nat) (positive : Omega.Nat.lt Omega.Nat.zero n) :
    Omega.Exists (fun s : NatList =>
      Omega.And (Omega.And (NatList.AllPrime s) (Omega.Eq s.prod n))
        (∀ t, NatList.AllPrime t → Omega.Eq t.prod n → NatList.Perm t s)) :=
  Omega.Arithmetic.unique_prime_factorization n positive

/-- For a positive number `n` and a list of different primes, the product of the powers
`p ^ v_p(n)` over the list equals `n` exactly when the list contains every prime divisor of `n`. -/
theorem prime_power_product_iff {n : Omega.Nat} (positive : Omega.Nat.lt Omega.Nat.zero n)
    {s : NatList} (primes : NatList.AllPrime s) (distinct : NatList.Distinct s) :
    Omega.Iff (Omega.Eq (NatList.powers s (fun p => valuation p n)).prod n)
      (∀ p, IsPrime p → Omega.Arithmetic.Dvd p n → NatList.Mem p s) :=
  Omega.Arithmetic.prod_powers_valuation_iff positive primes distinct

/-- For positive numbers, `a` divides `b` exactly when no prime has a larger exponent in `a` than in
`b`, and `a` equals `b` exactly when every prime has the same exponent in both. -/
theorem exponents_decide_divisibility {a b : Omega.Nat}
    (positive : Omega.Nat.lt Omega.Nat.zero a) (positive' : Omega.Nat.lt Omega.Nat.zero b) :
    Omega.And
      (Omega.Iff (Omega.Arithmetic.Dvd a b)
        (∀ p, IsPrime p → Omega.Nat.le (valuation p a) (valuation p b)))
      (Omega.Iff (Omega.Eq a b)
        (∀ p, IsPrime p → Omega.Eq (valuation p a) (valuation p b))) :=
  Omega.And.intro (Omega.Arithmetic.dvd_iff_valuation_le positive positive')
    (Omega.Arithmetic.eq_iff_valuation_eq positive positive')

end D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition
