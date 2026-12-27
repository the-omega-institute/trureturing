/- GID: D5/S3/Arith/EuclideanDivision/BaseExpansion
   generality: G
   mirror-B: D5/B/S3/Arith/EuclideanDivision/BaseExpansion
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Repeated division by a base of at least two gives the unique finite digit expansion. -/

module
prelude
public import OmegaMath.Arithmetic.LimbExpansion

/-! Expansion of a natural number `N` in a base `B` by repeated division with remainder.

`limbQuotient B N i` is the number left after `i` divisions, `limbDigit B N i` is its remainder
modulo `B`, and `limbCount B N` is the number of divisions that take `N` to zero. Digit lists start
with the lowest digit, and `limbValue B` evaluates them. The theorems apply proofs from
`Omega.Arithmetic` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.EuclideanDivision.BaseExpansion

open Omega Omega.Arithmetic

/-- For `B ≥ 2` and `N > 0` the number `K` of divisions is the only number with
`B^(K-1) ≤ N < B^K`. The number left after `i` divisions is the quotient of `N` by `B^i`, and it is
positive exactly for `i < K`. -/
theorem digit_count {B N : Omega.Nat} (hB : Omega.Nat.le Omega.Nat.one.succ B)
    (hN : Omega.Nat.lt Omega.Nat.zero N) :
    Omega.And
      (∀ k : Omega.Nat,
        Omega.Iff (Omega.And (Omega.Nat.le (Omega.Nat.pow B k.pred) N)
            (Omega.Nat.lt N (Omega.Nat.pow B k)))
          (Omega.Eq k (limbCount B N)))
      (∀ i : Omega.Nat,
        Omega.And (Omega.Eq (limbQuotient B N i) (divMod N (Omega.Nat.pow B i)).quotient)
          (Omega.Iff (Omega.Nat.lt Omega.Nat.zero (limbQuotient B N i))
            (Omega.Nat.lt i (limbCount B N)))) :=
  Omega.And.intro (limb_count_iff hB hN)
    (fun i => Omega.And.intro
      (limbQuotient_eq_quotient_pow (Omega.Nat.le_of_succ_le hB) N i)
      (limbQuotient_pos_iff_lt_count hB N i))

/-- For `B ≥ 2` every digit is below `B`, the digits weighted by the powers of `B` add up to `N`,
and for `N > 0` the top digit is not zero. -/
theorem digits_reconstruct {B : Omega.Nat} (hB : Omega.Nat.le Omega.Nat.one.succ B)
    (N : Omega.Nat) :
    Omega.And (∀ i : Omega.Nat, Omega.Nat.lt (limbDigit B N i) B)
      (Omega.And
        (Omega.Eq N (sumRange Omega.Nat.zero Omega.Nat.add
          (fun i => (limbDigit B N i).mul (Omega.Nat.pow B i)) (limbCount B N)))
        (Omega.Nat.lt Omega.Nat.zero N →
          Omega.Not (Omega.Eq (limbDigit B N (limbCount B N).pred) Omega.Nat.zero))) :=
  Omega.And.intro (limbDigit_lt (Omega.Nat.le_of_succ_le hB) N)
    (Omega.And.intro (limb_reconstruct hB N) (fun hN => (limb_digits hB hN).right.right))

/-- For `B ≥ 2` every natural number has exactly one digit list with entries below `B` that is
either the single digit zero or nonempty with a nonzero top digit. For `N > 0` it consists of the
`K` successive remainders, and zero is written with the single digit zero. -/
theorem expansion_unique {B : Omega.Nat} (hB : Omega.Nat.le Omega.Nat.one.succ B)
    (N : Omega.Nat) :
    Omega.And
      (∀ digits : NatList,
        Omega.Iff
          (Omega.And (LimbsBelow B digits)
            (Omega.And
              (Omega.Or (Omega.Eq digits (NatList.cons Omega.Nat.zero NatList.nil))
                (Omega.And (Omega.Not (Omega.Eq digits NatList.nil)) (TopLimbNonzero digits)))
              (Omega.Eq (limbValue B digits) N)))
          (Omega.Eq digits (limbExpansion B N)))
      (Omega.And
        (Omega.Nat.lt Omega.Nat.zero N →
          Omega.And (Omega.Eq (limbExpansion B N) (limbs B N))
            (Omega.And (Omega.Eq (limbLength (limbs B N)) (limbCount B N))
              (∀ i : Omega.Nat, Omega.Nat.lt i (limbCount B N) →
                Omega.Eq (limbEntry (limbs B N) i) (limbDigit B N i))))
        (Omega.Eq (limbExpansion B Omega.Nat.zero)
          (NatList.cons Omega.Nat.zero NatList.nil))) :=
  Omega.And.intro (limbExpansion_unique hB N)
    (Omega.And.intro
      (fun hN => Omega.And.intro (limbExpansion_of_pos B hN)
        (Omega.And.intro (limbs_spec hB N).left (limbs_spec hB N).right.left))
      (limbExpansion_zero B))

end D5.S3.Arith.EuclideanDivision.BaseExpansion
