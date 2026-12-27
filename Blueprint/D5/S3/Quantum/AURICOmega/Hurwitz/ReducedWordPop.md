# Popping the last letter of a reduced quaternion word

## Abstract

On the product of a reduced word in the six norm-five quaternions, a pop gate fires exactly for the last letter and removes it.

The six letters are the integer quaternions 1 + 2i, 1 - 2i, 1 + 2j, 1 - 2j, 1 + 2k and 1 - 2k of squared norm 5, and conj(g) is the conjugate of the letter g. A word is a finite list of letters. It is reduced when no letter is followed by its conjugate. The product of the letters of w from left to right is value(w), and the word w followed by the letter g is wg.

The pop gate of a letter g takes a quaternion p to the integer quaternion q when p · conj(g) = 5q, and it is blocked when a coordinate of p · conj(g) is not divisible by 5.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (A pop gate reads the last letter).**

$${(\forall w, g, q, \operatorname{reduced}\left(w\right) \Rightarrow \left(\operatorname{value}\left(w\right) \cdot \operatorname{conj}\left(g\right) = 5 \cdot q \Leftrightarrow {(\exists v, w = \operatorname{append}\left(v, g\right) \land q = \operatorname{value}\left(v\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/ReducedWordPop.pop_iff_last_letter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The word append(v, g) is vg. Thus the gate of g fires on the product of a reduced word exactly when the word is nonempty and ends in g, and its output is then the product of the word without that letter. On the empty word no pop gate fires.

If w = vg, then value(w) · conj(g) = 5 value(v). Otherwise w followed by conj(g) is again a reduced word, and the four coordinates of its product are not all divisible by 5. The hypothesis that w is reduced cannot be dropped, by the module on words that are not reduced.

This is Omega.Computability.QuaternionStack.pop_step_iff.

**Theorem 1.2 (Exactly one pop gate is enabled).**

$${(\forall w, \left(\operatorname{reduced}\left(w\right) \land \left(\neg {(\operatorname{empty}\left(w\right))}\right)\right) \Rightarrow {(\exists g, \operatorname{enabled}\left(w, g\right) \land {(\forall h, \operatorname{enabled}\left(w, h\right) \Rightarrow h = g)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/ReducedWordPop.exactly_one_pop_enabled` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement enabled(w, g) says that the pop gate of g fires on value(w).

This is Omega.Computability.QuaternionStack.unique_pop.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/ReducedWordPop.exactly_one_pop_enabled`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/ReducedWordPop.pop_iff_last_letter`
