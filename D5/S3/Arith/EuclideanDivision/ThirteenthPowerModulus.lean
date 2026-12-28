/- GID: D5/S3/Arith/EuclideanDivision/ThirteenthPowerModulus
   generality: I
   mirror-B: D5/B/S3/Arith/EuclideanDivision/ThirteenthPowerModulus
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The moduli g with n^13 ≡ n (mod g) for all integers n are the divisors of 2730 = 2*3*5*7*13. -/

module
prelude
public import OmegaMath.Arithmetic.PowerCongruence

/-! The congruence of `n^13` and `n` for all integers `n`.

`modulus` is the product `2 * 3 * 5 * 7 * 13`, which is 2730. The theorem applies proofs from
`Omega.Arithmetic.PowerThirteen` of OmegaMath.
-/

@[expose] public section

namespace D5.S3.Arith.EuclideanDivision.ThirteenthPowerModulus

open Omega Omega.Arithmetic Omega.Arithmetic.PowerThirteen

/-- A natural number `g`, zero included, divides `n^13 - n` for every integer `n` exactly when `g`
divides 2730. The number 2730 itself has this property, and it is the largest one. -/
theorem thirteenth_power_moduli :
    Omega.And
      (∀ g : Omega.Nat,
        Omega.Iff
          (∀ n : Omega.Int, IntDvd (Omega.Int.ofNat g) ((intPow n thirteen).sub n))
          (Omega.Arithmetic.Dvd g modulus))
      (Omega.And
        (∀ n : Omega.Int, IntDvd (Omega.Int.ofNat modulus) ((intPow n thirteen).sub n))
        (∀ g : Omega.Nat,
          (∀ n : Omega.Int, IntDvd (Omega.Int.ofNat g) ((intPow n thirteen).sub n)) →
            Omega.Nat.le g modulus)) :=
  Omega.And.intro pow_thirteen_modulus_iff pow_thirteen_modulus_max

end D5.S3.Arith.EuclideanDivision.ThirteenthPowerModulus
