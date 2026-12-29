/- GID: D5/S3/Quantum/AURICOmega/Hurwitz/ReducedWordPop
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Hurwitz/ReducedWordPop
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: On the product of a reduced word in the six norm-five quaternions, a pop gate fires exactly for the last letter and removes it. -/

module
prelude
public import OmegaMath.Computability.QuaternionStack

/-! The six integer quaternions of squared norm five as a last-in first-out stack.

The letters are `1 + 2i`, `1 - 2i`, `1 + 2j`, `1 - 2j`, `1 + 2k` and `1 - 2k`. A word is reduced
when no letter is followed by its conjugate. The state `stack w` holds the four coordinates of the
product of the letters of `w` from left to right, and `snoc w g` is the word `w` followed by the
letter `g`. The gate `pop g` with denominator five multiplies a state on the right by the conjugate
of `g` and fires exactly when all four coordinates of the product are divisible by five. Its output
is the product divided by five.

The theorems apply proofs from `Omega.Computability.QuaternionStack` of OmegaMath.
-/

public section

namespace D5.S3.Quantum.AURICOmega.Hurwitz.ReducedWordPop

open Omega
open Omega.Hurwitz (Generator)
open Omega.Hurwitz.FreeGroup (Word IsReduced five)
open Omega.Computability.QuaternionStack (stack pop snoc)
open Omega.Computability.QuaternionFractran (Step Enabled)

/-- Popping a reduced word. For a reduced word `w`, a letter `g` and a state `q`, the gate `pop g`
with denominator five takes the product of `w` to `q` exactly when `w` is some word `rest` followed
by `g` and `q` is the product of `rest`. In particular, no pop gate fires on the empty word, and a
gate whose letter is not the last one does not fire. -/
theorem pop_iff_last_letter (w : Word) (reduced : IsReduced w) (g : Generator)
    (q : Omega.Geometry.BargmannGram.Quad4) :
    Omega.Iff (Step (stack w) (pop g) five q)
      (Omega.Exists (fun rest => Omega.And (Omega.Eq w (snoc rest g)) (Omega.Eq q (stack rest)))) :=
  Omega.Computability.QuaternionStack.pop_step_iff w reduced g q

/-- Determinism of popping. On the product of a nonempty reduced word exactly one of the six pop
gates with denominator five is enabled. -/
theorem exactly_one_pop_enabled (w : Word) (reduced : IsReduced w)
    (nonempty : Omega.Not (Omega.Eq w Word.nil)) :
    Omega.Exists (fun g => Omega.And (Enabled (stack w) (pop g) five)
      (∀ h, Enabled (stack w) (pop h) five → Omega.Eq h g)) :=
  Omega.Computability.QuaternionStack.unique_pop w reduced nonempty

end D5.S3.Quantum.AURICOmega.Hurwitz.ReducedWordPop
