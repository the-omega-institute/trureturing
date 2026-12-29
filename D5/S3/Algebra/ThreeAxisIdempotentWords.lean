/- GID: D5/S3/Algebra/ThreeAxisIdempotentWords
   generality: I
   mirror-B: D5/B/S3/Algebra/ThreeAxisIdempotentWords
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: There are 125 idempotent words on three axes over the field with four elements, and C(3, r) * 4 ^ (3 - r) of them keep exactly r axes. -/

module
prelude
public import OmegaMath.Algebra.Ring.AxisAffine.WordCount

/-! The number of idempotent words on three axes.

A word is a pair `(a, b)` of vectors with three coordinates in the field with four elements. It
acts on vectors by `x ↦ a * x + b`, computed on each axis separately. A word is idempotent when it
equals its own square, and it keeps an axis when its multiplier `a` is one there. `HasCount E P n`
says that exactly `n` elements satisfy `P` when elements are compared by `E`.

The theorem applies proofs from `Omega.ClosedWord` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.ThreeAxisIdempotentWords

open Omega Omega.FiniteCount Omega.ClosedWord

/-- Exactly `125` words are idempotent, and for every `r` exactly `C(3, r) * 4 ^ (3 - r)` of them
keep exactly `r` axes. For `r = 0, 1, 2, 3` these are `64`, `48`, `12` and `1` words, and for
larger `r` there are none. -/
theorem idempotent_word_counts :
    Omega.And (HasCount (Omega.Eq (α := Word)) Word.Idempotent 125)
      (∀ r : Omega.Nat, HasCount (Omega.Eq (α := Word))
        (fun P => Omega.And P.Idempotent (HasCount (Omega.Eq (α := Axis)) P.Keeps r))
        (Omega.Nat.mul (Omega.Nat.binomial 3 r) (Omega.Nat.pow 4 (Omega.Nat.sub 3 r)))) :=
  Omega.And.intro Word.hasCount_idempotent Word.hasCount_idempotent_of_rank

end D5.S3.Algebra.ThreeAxisIdempotentWords
