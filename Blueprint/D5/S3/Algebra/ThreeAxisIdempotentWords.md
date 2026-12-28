# The idempotent words on three axes

## Abstract

There are 125 idempotent words on three axes over the field with four elements, and C(3, r) * 4 ^ (3 - r) of them keep exactly r axes.

A word is a pair (a, b) of vectors with three coordinates in the field with four elements. It acts on vectors by x ↦ a x + b, computed on each axis separately. A word is idempotent when it equals its own square, and it keeps an axis when its multiplier is 1 there.

The property idempotentKeeping(r) says that the word is idempotent and keeps exactly r axes, and count(P) = n says that exactly n words have the property P.

The mathematics belongs to OmegaMath, and the theorem below applies its proofs.

**Theorem 1.1 (There are 125 idempotent words).**

$$\operatorname{count}\left(idempotent\right) = 125 \land {(\forall r, \operatorname{count}\left(\operatorname{idempotentKeeping}\left(r\right)\right) = \operatorname{binomial}\left(3, r\right) \cdot 4^{{(3 - r)}})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ThreeAxisIdempotentWords.idempotent_word_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The numbers for r = 0, 1, 2, 3 are 64, 48, 12 and 1, and their sum is 125. For larger r the binomial coefficient is 0.

The clauses are Omega.ClosedWord.Word.hasCount_idempotent and hasCount_idempotent_of_rank. They follow from the general counts of idempotent axiswise affine maps.

## References

- Truth anchor: `D5/S3/Algebra/ThreeAxisIdempotentWords.idempotent_word_counts`
