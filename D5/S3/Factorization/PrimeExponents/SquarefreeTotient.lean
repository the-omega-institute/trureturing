/- GID: D5/S3/Factorization/PrimeExponents/SquarefreeTotient
   generality: G
   mirror-B: D5/B/S3/Factorization/PrimeExponents/SquarefreeTotient
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Euler's totient counts coprime residues, and it is the product of p - 1 over the prime divisors exactly for squarefree numbers. -/

module
prelude
public import OmegaMath.Arithmetic.Factorization.Totient

/-! Euler's totient and squarefree numbers.

A number is squarefree when one is the only number whose square divides it, so zero is not
squarefree. The difference `p - 1` is formed for primes only, where it is not truncated. The
theorems apply proofs from `Omega.Arithmetic` of OmegaMath.
-/

public section

namespace D5.S3.Factorization.PrimeExponents.SquarefreeTotient

open Omega.Arithmetic (IsPrime NatList totient Squarefree)

/-- The totient of `n` is the number of `k < n` whose greatest common divisor with `n` is one. -/
theorem totient_counts_coprime_numbers (n : Omega.Nat) :
    Omega.Exists (fun s : NatList => Omega.And (Omega.Eq (totient n) s.length)
      (Omega.And (NatList.Distinct s)
        (∀ k, Omega.Iff (NatList.Mem k s) (Omega.And (Omega.Nat.lt k n)
          (Omega.Eq (Omega.Arithmetic.gcd k n) Omega.Nat.one))))) :=
  Omega.Arithmetic.totient_eq_length n

/-- The different prime divisors of a positive number `d` form a finite list. For every such list,
`d` is squarefree exactly when its totient is the product of the numbers `p - 1` over the list. -/
theorem squarefree_iff_totient_is_product {d : Omega.Nat}
    (positive : Omega.Nat.lt Omega.Nat.zero d) :
    Omega.And
      (Omega.Exists (fun s : NatList => Omega.And (NatList.Distinct s)
        (∀ p, Omega.Iff (NatList.Mem p s)
          (Omega.And (IsPrime p) (Omega.Arithmetic.Dvd p d)))))
      (∀ s : NatList, NatList.Distinct s →
        (∀ p, Omega.Iff (NatList.Mem p s)
          (Omega.And (IsPrime p) (Omega.Arithmetic.Dvd p d))) →
        Omega.Iff (Squarefree d) (Omega.Eq (totient d)
          (NatList.map (fun p => Omega.Nat.sub p Omega.Nat.one) s).prod)) :=
  Omega.And.intro
    (Omega.Exists.intro (Omega.Arithmetic.primeDivisors d)
      (Omega.And.intro (Omega.Arithmetic.distinct_primeDivisors d)
        (Omega.Arithmetic.mem_primeDivisors_iff positive)))
    (fun _ distinct member =>
      Omega.Arithmetic.squarefree_iff_totient_eq_prod positive distinct member)

end D5.S3.Factorization.PrimeExponents.SquarefreeTotient
