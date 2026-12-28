/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: How many triples of binary words a labeling carries from x - y + z modulo a power of two to bitwise exclusive or, with bounds along towers of compatible labelings. -/

module
prelude
public import OmegaMath.Combinatorics.HeapAgreement.Digits
public import OmegaMath.Combinatorics.HeapAgreement.Tower

/-! Labelings of binary words that turn `x - y + z` into exclusive or.

A word of width `m` writes a number below `2 ^ m`, and `heap x y z` is `x - y + z` modulo `2 ^ m`.
A labeling `q` gives every word of width `m` a word of width `m`. `agreementCount q` is the number
of ordered triples `(x, y, z)` for which the label of `x - y + z` is the bitwise exclusive or of the
labels of `x`, `y` and `z`.

A labeling of words with one more bit is compatible with `q` when dropping the highest bit commutes
with labeling, and it separates fibers when two words that differ only in the highest bit always
have different labels. `word₂ a b` is the two-bit word with highest bit `a` and lowest bit `b`. The
theorems apply proofs from `Omega.HeapAgreement` of OmegaMath.
-/

public section

namespace D5.S3.FiniteGroups.HeapDiscrepancy.BinaryWordAgreement

open Omega (FixedWord)
open Omega.HeapAgreement (agreementCount Compatible SeparatesFibers word₂)
open Omega.FixedWord (bitValue same)

/-- The labeling of words of width `m + 1` by themselves agrees on exactly `8 * 6 ^ m` triples. -/
theorem identity_labeling_count (m : Omega.Nat) :
    Omega.Eq (agreementCount (fun x : FixedWord m.succ => x))
      (Omega.Nat.mul 8 (Omega.Nat.pow 6 m)) :=
  Omega.HeapAgreement.agreementCount_digits m

/-- Let `Q` be a compatible lift of `q` and `R` a compatible lift of `Q`, both separating fibers,
where `q` labels words of width `m`, and let `N = 2 ^ m`. The count of `R` is at least twice the
count of `Q` plus `32 * (2 * N ^ 2 - N)` and at most six times the count of `Q`. -/
theorem two_lift_bounds {m : Omega.Nat} {q : FixedWord m → FixedWord m}
    {Q : FixedWord m.succ → FixedWord m.succ}
    {R : FixedWord m.succ.succ → FixedWord m.succ.succ}
    (lower : Compatible q Q) (upper : Compatible Q R)
    (lowerSeparates : SeparatesFibers Q) (upperSeparates : SeparatesFibers R) :
    Omega.And
      (Omega.Nat.le ((Omega.Nat.mul 2 (agreementCount Q)).add
          (Omega.Nat.mul 32
            ((Omega.Nat.mul 2 (Omega.Nat.pow (Omega.Nat.pow 2 m) 2)).sub (Omega.Nat.pow 2 m))))
        (agreementCount R))
      (Omega.Nat.le (agreementCount R) (Omega.Nat.mul 6 (agreementCount Q))) :=
  Omega.HeapAgreement.agreementCount_succ_bounds lower upper lowerSeparates upperSeparates

/-- Let a labeling of the four words of width two give them the labels `a`, `b`, `c`, `d` in the
order `0`, `1`, `2`, `3`. Its count is `32`, plus `8` if `a = c`, plus `8` if `b = d`, plus `16` if
`d` is the exclusive or of `a`, `b` and `c`. -/
theorem four_label_count (q : FixedWord 2 → FixedWord 2) :
    Omega.Eq (agreementCount q)
      (((Omega.Nat.add 32
          (Omega.Nat.mul 8 (bitValue (same (q (word₂ Omega.Bool.false Omega.Bool.false))
            (q (word₂ Omega.Bool.true Omega.Bool.false)))))).add
          (Omega.Nat.mul 8 (bitValue (same (q (word₂ Omega.Bool.false Omega.Bool.true))
            (q (word₂ Omega.Bool.true Omega.Bool.true)))))).add
        (Omega.Nat.mul 16 (bitValue (same (q (word₂ Omega.Bool.true Omega.Bool.true))
          (FixedWord.xor (FixedWord.xor (q (word₂ Omega.Bool.false Omega.Bool.false))
            (q (word₂ Omega.Bool.false Omega.Bool.true)))
            (q (word₂ Omega.Bool.true Omega.Bool.false))))))) :=
  Omega.Eq.trans (Omega.HeapAgreement.agreementCount_width_two q)
    (Omega.HeapAgreement.fourScore_eq _ _ _)

/-- A compatible lift to words of width three that separates fibers has four times the count of the
labeling of words of width two, plus `96`. The labeling of width two is arbitrary. -/
theorem lift_to_width_three_count {q : FixedWord 2 → FixedWord 2} {Q : FixedWord 3 → FixedWord 3}
    (lift : Compatible q Q) (separates : SeparatesFibers Q) :
    Omega.Eq (agreementCount Q) ((Omega.Nat.mul 4 (agreementCount q)).add 96) :=
  Omega.HeapAgreement.agreementCount_width_three lift separates

/-- Let a labeling be given at every width up to `m + 1`. If words of width two occur, let the words
`0` and `2` have different labels or the words `1` and `3` have different labels. Let every step
from a width `j ≥ 2` to the next be a compatible lift that separates fibers. Then the labeling of
width `m + 1` agrees on at most `8 * 6 ^ m` triples. -/
theorem tower_bound (m : Omega.Nat)
    (q : (j : Omega.Nat) → Omega.Nat.le j m.succ → FixedWord j → FixedWord j)
    (base : ∀ h : Omega.Nat.le 2 m.succ,
      Omega.Or
        (Omega.Not (Omega.Eq (q 2 h (word₂ Omega.Bool.false Omega.Bool.false))
          (q 2 h (word₂ Omega.Bool.true Omega.Bool.false))))
        (Omega.Not (Omega.Eq (q 2 h (word₂ Omega.Bool.false Omega.Bool.true))
          (q 2 h (word₂ Omega.Bool.true Omega.Bool.true)))))
    (step : ∀ (j : Omega.Nat) (hj : Omega.Nat.le j.succ m.succ), Omega.Nat.le 2 j →
      Omega.And (Compatible (q j (Omega.Nat.le_of_succ_le hj)) (q j.succ hj))
        (SeparatesFibers (q j.succ hj))) :
    Omega.Nat.le (agreementCount (q m.succ (Omega.Nat.le_refl m.succ)))
      (Omega.Nat.mul 8 (Omega.Nat.pow 6 m)) :=
  Omega.HeapAgreement.agreementCount_prefix_le m q base step

end D5.S3.FiniteGroups.HeapDiscrepancy.BinaryWordAgreement
