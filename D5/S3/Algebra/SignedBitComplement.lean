/- GID: D5/S3/Algebra/SignedBitComplement
   generality: I
   mirror-B: D5/B/S3/Algebra/SignedBitComplement
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The signed complement of six-bit words exchanges bitwise "and" with "or". The eight words it fixes and the eight words whose join with their complement is full are listed. -/

module
prelude
public import OmegaMath.Algebra.ClosedWord.Complement

/-! The signed complement on words of six bits.

A word has two bits `(g, p)` on each of three axes, and the complement sends them to
`(1 - p, 1 - g)`. The pair `(g, p)` has the code `2 * g + p`, and a word with the codes `x₁`, `x₂`
and `x₃` on its axes has the code `x₁ + 4 * x₂ + 16 * x₃`. The operations `meet` and `join` are
bitwise "and" and "or".

The theorems apply proofs from `Omega.ClosedWord.Point` of OmegaMath.
-/

public section

namespace D5.S3.Algebra.SignedBitComplement

open Omega
open Omega.ClosedWord

/-- The De Morgan laws. The signed complement is an involution, it sends bitwise "and" to bitwise
"or", and it sends bitwise "or" to bitwise "and". -/
theorem involution_exchanges_and_or :
    Omega.And (∀ x : Point, Omega.Eq x.complement.complement x)
      (Omega.And (∀ x y : Point,
          Omega.Eq (x.meet y).complement (x.complement.join y.complement))
        (∀ x y : Point, Omega.Eq (x.join y).complement (x.complement.meet y.complement))) :=
  Omega.And.intro Point.complement_complement
    (Omega.And.intro Point.complement_meet Point.complement_join)

/-- The fixed words. The signed complement fixes a word exactly when the two bits differ on every
axis, and these are exactly the words with the codes `21`, `22`, `25`, `26`, `37`, `38`, `41` and
`42`. -/
theorem fixed_iff (x : Point) :
    Omega.And
      (Omega.Iff (Omega.Eq x.complement x)
        (∀ i, Omega.Not (Omega.Eq (x.get i).high (x.get i).low)))
      (Omega.Iff (Omega.Eq x.complement x)
        (Omega.Or (Omega.Eq x.code 21) (Omega.Or (Omega.Eq x.code 22)
          (Omega.Or (Omega.Eq x.code 25) (Omega.Or (Omega.Eq x.code 26)
            (Omega.Or (Omega.Eq x.code 37) (Omega.Or (Omega.Eq x.code 38)
              (Omega.Or (Omega.Eq x.code 41) (Omega.Eq x.code 42))))))))) :=
  Omega.And.intro (Point.complement_eq_self_iff x) (Point.complement_eq_self_iff_code x)

/-- The law of excluded middle. The bitwise "or" of a word with its signed complement has all six
bits set, which is the word with the code `63`, exactly when the two bits are equal on every axis,
and these are exactly the words with the codes `0`, `3`, `12`, `15`, `48`, `51`, `60` and `63`. -/
theorem join_full_iff (x : Point) :
    Omega.And
      (Omega.Iff (Omega.Eq (x.join x.complement) (Point.const F4.three))
        (∀ i, Omega.Eq (x.get i).high (x.get i).low))
      (Omega.Iff (Omega.Eq (x.join x.complement).code 63)
        (Omega.Or (Omega.Eq x.code 0) (Omega.Or (Omega.Eq x.code 3)
          (Omega.Or (Omega.Eq x.code 12) (Omega.Or (Omega.Eq x.code 15)
            (Omega.Or (Omega.Eq x.code 48) (Omega.Or (Omega.Eq x.code 51)
              (Omega.Or (Omega.Eq x.code 60) (Omega.Eq x.code 63))))))))) :=
  Omega.And.intro (Point.join_complement_eq_top_iff x) (Point.join_complement_eq_top_iff_code x)

end D5.S3.Algebra.SignedBitComplement
