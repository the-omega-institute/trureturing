/- GID: D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation.EveryPopReadsLastLetter; result=D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation.reducedness_is_necessary; claim=D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation.EveryPopReadsLastLetter
   digest: Without the reducedness hypothesis, a pop gate can fire for a letter that is not the last one. -/

module
prelude
public import OmegaMath.Computability.QuaternionStack

/-! The reducedness hypothesis of the pop criterion cannot be dropped.

The refutation applies `Omega.Computability.QuaternionStack.unreduced_pop_fails` of OmegaMath. Its
witness uses that a letter times its conjugate is the scalar five for every letter, so that the
words `(1 + 2i)(1 - 2i)` and `(1 + 2j)(1 - 2j)` have the same product.
-/

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.Hurwitz.UnreducedWordPopRefutation

open Omega
open Omega.Hurwitz (Generator)
open Omega.Hurwitz.FreeGroup (Word five)
open Omega.Computability.QuaternionStack (stack pop snoc)
open Omega.Computability.QuaternionFractran (Enabled)

/-- The refuted claim. For every word in the six quaternions of squared norm five, reduced or not, a
pop gate with denominator five that is enabled on the product of the word belongs to the last letter
of the word. -/
def EveryPopReadsLastLetter : Prop :=
  ∀ (w : Word) (g : Generator), Enabled (stack w) (pop g) five →
    Omega.Exists (fun rest => Omega.Eq w (snoc rest g))

/-- The pop criterion fails for words that are not reduced. -/
theorem reducedness_is_necessary : Omega.Not EveryPopReadsLastLetter :=
  fun claim => Omega.Computability.QuaternionStack.unreduced_pop_fails.elim fun _ witness =>
    witness.elim fun w found => found.right.right.elim fun g pops =>
      pops.right (claim w g pops.left)

end D5.S3.Quantum.AURICOmega.Hurwitz.UnreducedWordPopRefutation
