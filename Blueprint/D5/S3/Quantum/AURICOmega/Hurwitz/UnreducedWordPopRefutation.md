# The pop criterion fails for words that are not reduced

## Abstract

Without the reducedness hypothesis, a pop gate can fire for a letter that is not the last one.

The six letters are the integer quaternions 1 + 2i, 1 - 2i, 1 + 2j, 1 - 2j, 1 + 2k and 1 - 2k of squared norm 5, and conj(g) is the conjugate of the letter g. A word is a finite list of letters. It is reduced when no letter is followed by its conjugate. The product of the letters of w from left to right is value(w), and the word w followed by the letter g is wg.

The statement enabled(w, g) says that the four coordinates of value(w) · conj(g) are divisible by 5, so that the pop gate of g fires on value(w). The word append(v, g) is vg.

The mathematics belongs to OmegaMath, and the refutation applies its proof.

**Definition 1.1 (The claim without reducedness).**

$$claim \Leftrightarrow {(\forall w, g, \operatorname{enabled}\left(w, g\right) \Rightarrow {(\exists v, w = \operatorname{append}\left(v, g\right))})}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation.EveryPopReadsLastLetter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The module on popping reduced words proves this implication for reduced words.

**Theorem 1.2 (The claim is false).**

$$\neg {(claim)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation.reducedness_is_necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The words (1 + 2i)(1 - 2i) and (1 + 2j)(1 - 2j) are different, and both have the product 5. The gate of the letter 1 - 2i fires on this product, but the second word ends in 1 - 2j.

This applies Omega.Computability.QuaternionStack.unreduced_pop_fails.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation.EveryPopReadsLastLetter`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation.reducedness_is_necessary`
