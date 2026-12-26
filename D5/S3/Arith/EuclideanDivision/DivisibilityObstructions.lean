/- GID: D5/S3/Arith/EuclideanDivision/DivisibilityObstructions
   generality: G
   mirror-B: D5/B/S3/Arith/EuclideanDivision/DivisibilityObstructions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One remainder determines another exactly by divisibility, and three times a nonzero square is no square. -/

module
prelude
public import OmegaMath.Arithmetic.Euclidean.ClockReadout
public import OmegaMath.Arithmetic.Euclidean.SquareObstruction

/-! What divisibility allows and forbids for remainders and for squares.

The theorems apply proofs from `Omega.Arithmetic` of OmegaMath.
-/

namespace D5.S3.Arith.EuclideanDivision.DivisibilityObstructions

open Omega Omega.Arithmetic

/-- For positive `m` and `d`, the remainder of every natural number modulo `d` is a function of its
remainder modulo `m` exactly when `d` divides `m`. -/
public theorem remainder_determined_iff_dvd {m d : Omega.Nat}
    (hm : Omega.Nat.lt Omega.Nat.zero m) (hd : Omega.Nat.lt Omega.Nat.zero d) :
    Omega.Iff (Omega.Exists (fun f : Omega.Nat → Omega.Nat =>
      ∀ t, Omega.Eq (f (divMod t m).remainder) (divMod t d).remainder)) (Omega.Arithmetic.Dvd d m) :=
  phaseDecoder_iff_dvd hm hd

/-- For positive `m` and `d`, some predicate of the remainder modulo `m` decides for every natural
number whether its remainder modulo `d` is zero exactly when `d` divides `m`. -/
public theorem zero_remainder_testable_iff_dvd {m d : Omega.Nat}
    (hm : Omega.Nat.lt Omega.Nat.zero m) (hd : Omega.Nat.lt Omega.Nat.zero d) :
    Omega.Iff (Omega.Exists (fun accept : Omega.Nat → Prop =>
      ∀ t, Omega.Iff (accept (divMod t m).remainder)
        (Omega.Eq (divMod t d).remainder Omega.Nat.zero))) (Omega.Arithmetic.Dvd d m) :=
  phaseResetTest_iff_dvd hm hd

/-- Three times the square of a nonzero natural number is not a square. Equivalently, no quotient of
natural numbers with nonzero denominator has square three. -/
public theorem square_ne_three_mul_square (a b : Omega.Nat)
    (hb : Omega.Not (Omega.Eq b Omega.Nat.zero)) :
    Omega.Not (Omega.Eq (a.mul a) (Omega.Nat.one.succ.succ.mul (b.mul b))) :=
  no_square_eq_three_mul_square a b hb

end D5.S3.Arith.EuclideanDivision.DivisibilityObstructions
