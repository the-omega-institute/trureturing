# The exact denominator of the rotation of a quaternion word

## Abstract

A word in the six norm-five quaternions is reduced exactly when five to its length is the exact denominator of its rotation matrix.

The six letters are the integer quaternions 1 + 2i, 1 - 2i, 1 + 2j, 1 - 2j, 1 + 2k and 1 - 2k of squared norm 5, and conj(g) is the conjugate of the letter g. A word is a finite list of letters. It is reduced when no letter is followed by its conjugate. The product of the letters of w from left to right is value(w).

The rotation R(w) is the matrix of v ↦ p v p⁻¹ on space for p = value(w). The matrix M(w) is the integer matrix of v ↦ p v conj(p), so that R(w) = M(w)/norm(p), and norm(p) is five to the length of w.

Modulo 5, the matrix M(g) of a letter is a column u(g) times a row v(g). For consecutive letters g and h of a word, the junction scalar is the product of the row v(g) with the column u(h), and junction(w) is the product of all junction scalars of w modulo 5.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The scaled rotation has rank at most one modulo five).**

$${(\forall w, \left(\neg {(\operatorname{empty}\left(w\right))}\right) \Rightarrow \left(\operatorname{congruent}\left(\operatorname{M}\left(w\right), \operatorname{junction}\left(w\right) \cdot \operatorname{u}\left(\operatorname{first}\left(w\right)\right) \cdot \operatorname{v}\left(\operatorname{last}\left(w\right)\right)\right) \land \left(\left(\neg {(\operatorname{junction}\left(w\right) = 0)}\right) \Leftrightarrow \operatorname{reduced}\left(w\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/WordRotationDenominator.scaled_rotation_rank_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement congruent(A, B) says that the matrices A and B agree modulo 5. The letters first(w) and last(w) are the first and the last letter of the nonempty word w. A junction scalar vanishes exactly when the second letter is the conjugate of the first.

This combines Omega.Hurwitz.FreeGroup.word_rotation_rank_one and Omega.Hurwitz.FreeGroup.junctionProduct_ne_zero_iff.

**Theorem 1.2 (A word is reduced exactly when its denominator is exact).**

$${(\forall w, \operatorname{denominator}\left(w\right) = 5^{\operatorname{length}\left(w\right)} \land \left(\operatorname{reduced}\left(w\right) \Leftrightarrow {(\forall d, \operatorname{integral}\left(d \cdot \operatorname{R}\left(w\right)\right) \Leftrightarrow 5^{\operatorname{length}\left(w\right)} \mid d)}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/WordRotationDenominator.reduced_iff_exact_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number denominator(w) is the denominator over which the library writes R(w), namely the squared norm of value(w). The statement integral(A) says that every entry of A is an integer, and d runs over the natural numbers. For a reduced word the numbers that clear all entries of R(w) are therefore exactly the multiples of five to its length. For a word that is not reduced some smaller power of five already clears them.

This combines Omega.Hurwitz.FreeGroup.word_rotation_den, reduced_word_rotation_clears_iff and reduced_iff_exact_denominator.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/WordRotationDenominator.reduced_iff_exact_denominator`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/WordRotationDenominator.scaled_rotation_rank_one`
