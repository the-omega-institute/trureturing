/- GID: D5/S3/Arith/EuclideanDivision/ReducedFractions
   generality: G
   mirror-B: D5/B/S3/Arith/EuclideanDivision/ReducedFractions
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Lowest terms by the greatest common divisor, and square roots that are no fraction. -/

module
prelude
public import OmegaMath.Arithmetic.Euclidean.NonsquareObstruction
public import OmegaMath.Arithmetic.Euclidean.Reduced

/-! Fractions in lowest terms, in denominator-cleared form: `a / b` and `s / r` agree when
`a r = s b`.

The quotient `Omega.Nat.div` rounds down; it is exact wherever it occurs here. The theorems apply
proofs from `Omega.Arithmetic` of OmegaMath.
-/

namespace D5.S3.Arith.EuclideanDivision.ReducedFractions

open Omega Omega.Arithmetic

/-- For `r > 0`, a number `b` is the positive denominator of a form of `s / r` in lowest terms
exactly when `b = r / gcd(s, r)`. In particular such a form exists. -/
public theorem reduced_denominator_iff {s r : Omega.Nat} (hr : Omega.Nat.lt Omega.Nat.zero r)
    (b : Omega.Nat) :
    Omega.Iff
      (Omega.Exists (fun a : Omega.Nat => Omega.And (Omega.Nat.lt Omega.Nat.zero b)
        (Omega.And (Omega.Eq (Omega.Arithmetic.gcd a b) Omega.Nat.one)
          (Omega.Eq (a.mul r) (s.mul b)))))
      (Omega.Eq b (Omega.Nat.div r (Omega.Arithmetic.gcd s r))) :=
  reduced_den_iff hr b

/-- The same for a signed numerator `n` and `r > 0`. A pair `m / b` with `|m|` and `b` coprime has
the same ratio as `n / r` exactly when `b = r / g` and `m g = n`, where `g = gcd(|n|, r)`. -/
public theorem signed_reduced_form_iff {n m : Omega.Int} {r b : Omega.Nat}
    (hr : Omega.Nat.lt Omega.Nat.zero r)
    (coprime : Omega.Eq (Omega.Arithmetic.gcd m.natAbs b) Omega.Nat.one) :
    Omega.Iff (Omega.Eq (m.mul (Omega.Int.ofNat r)) (n.mul (Omega.Int.ofNat b)))
      (Omega.And (Omega.Eq b (Omega.Nat.div r (Omega.Arithmetic.gcd n.natAbs r)))
        (Omega.Eq (m.mul (Omega.Int.ofNat (Omega.Arithmetic.gcd n.natAbs r))) n)) :=
  int_same_ratio_iff_reduced hr coprime

/-- A natural number `D` is not a square exactly when no fraction `m / n` has square `D`: the
equation `m² = D n²` then forces `n = 0`. Two is not a square, so `m² = 2 n²` forces `n = 0`. -/
public theorem nonsquare_iff_no_fraction :
    Omega.And
      (∀ D : Omega.Nat,
        Omega.Iff (∀ q : Omega.Nat, Omega.Not (Omega.Eq (q.mul q) D))
          (∀ m n : Omega.Nat, Omega.Eq (m.mul m) (D.mul (n.mul n)) →
            Omega.Eq n Omega.Nat.zero))
      (∀ m n : Omega.Nat, Omega.Eq (m.mul m) (Omega.Nat.one.succ.mul (n.mul n)) →
        Omega.Eq n Omega.Nat.zero) :=
  Omega.And.intro (fun _ => nonsquare_iff)
    (fun _ _ h => eq_zero_of_square_eq_two_mul_square h)

end D5.S3.Arith.EuclideanDivision.ReducedFractions
