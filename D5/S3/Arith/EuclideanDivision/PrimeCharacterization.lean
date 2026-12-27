/- GID: D5/S3/Arith/EuclideanDivision/PrimeCharacterization
   generality: G
   mirror-B: D5/B/S3/Arith/EuclideanDivision/PrimeCharacterization
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Euclid's lemma characterizes the primes above one; a prime divides a list product iff it divides an entry. -/

module
prelude
public import OmegaMath.Arithmetic.Euclidean.EuclidLemma

/-! Euclid's lemma for products of two numbers and for products of finite lists.

The theorems apply proofs from `Omega.Arithmetic` of OmegaMath. One direction of the first theorem
is the statement of `D5/S3/Arith/EuclidLemma.euclid_prime_dvd_mul`, whose proof uses the ported
library `OmegaMathlib`; the proof here stays inside OmegaMath.
-/

namespace D5.S3.Arith.EuclideanDivision.PrimeCharacterization

open Omega Omega.Arithmetic

/-- A natural number `p` is prime exactly when `p > 1` and `p` divides one of the two factors
whenever it divides a product. The forward direction is Euclid's lemma. -/
public theorem prime_iff_dvd_mul (p : Omega.Nat) :
    Omega.Iff (IsPrime p) (Omega.And (Omega.Nat.lt Omega.Nat.one p)
      (∀ a b : Omega.Nat, Omega.Arithmetic.Dvd p (a.mul b) →
        Omega.Or (Omega.Arithmetic.Dvd p a) (Omega.Arithmetic.Dvd p b))) :=
  isPrime_iff_dvd_mul p

/-- A prime divides the product of a finite list exactly when it divides an entry of the list. -/
public theorem prime_dvd_prod_iff {p : Omega.Nat} (hp : IsPrime p) (s : NatList) :
    Omega.Iff (Omega.Arithmetic.Dvd p s.prod)
      (Omega.Exists (fun m => Omega.And (NatList.Mem m s) (Omega.Arithmetic.Dvd p m))) :=
  NatList.prime_dvd_prod_iff hp s

end D5.S3.Arith.EuclideanDivision.PrimeCharacterization
