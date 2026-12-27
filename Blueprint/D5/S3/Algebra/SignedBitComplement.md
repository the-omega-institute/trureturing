# The signed complement of six-bit words

## Abstract

The signed complement of six-bit words exchanges bitwise "and" with "or". The eight words it fixes and the eight words whose join with their complement is full are listed.

A word x has two bits on each of three axes, high(x, i) and low(x, i) on the axis i. Its code is x₁ + 4 x₂ + 16 x₃, where xᵢ is twice the high bit plus the low bit on the axis i. The signed complement compl(x) has the high bit 1 - low(x, i) and the low bit 1 - high(x, i) on the axis i. The operations meet and join are bitwise "and" and "or".

The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on order-reversing involutions of a power set treats the general case over Mathlib.

**Theorem 1.1 (The De Morgan laws).**

$$\left({(\forall x, \operatorname{compl}\left(\operatorname{compl}\left(x\right)\right) = x)} \land {(\forall x, y, \operatorname{compl}\left(\operatorname{meet}\left(x, y\right)\right) = \operatorname{join}\left(\operatorname{compl}\left(x\right), \operatorname{compl}\left(y\right)\right))}\right) \land {(\forall x, y, \operatorname{compl}\left(\operatorname{join}\left(x, y\right)\right) = \operatorname{meet}\left(\operatorname{compl}\left(x\right), \operatorname{compl}\left(y\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/SignedBitComplement.involution_exchanges_and_or` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This combines complement_complement, complement_meet and complement_join of Omega.ClosedWord.Point.

**Theorem 1.2 (The eight fixed words).**

$${(\forall x, \left(\operatorname{compl}\left(x\right) = x \Leftrightarrow {(\forall i, \neg {(\operatorname{high}\left(x, i\right) = \operatorname{low}\left(x, i\right))})}\right) \land \left(\operatorname{compl}\left(x\right) = x \Leftrightarrow \left(\left(\left(\left(\left(\left(\left(\operatorname{code}\left(x\right) = 21 \lor \operatorname{code}\left(x\right) = 22\right) \lor \operatorname{code}\left(x\right) = 25\right) \lor \operatorname{code}\left(x\right) = 26\right) \lor \operatorname{code}\left(x\right) = 37\right) \lor \operatorname{code}\left(x\right) = 38\right) \lor \operatorname{code}\left(x\right) = 41\right) \lor \operatorname{code}\left(x\right) = 42\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/SignedBitComplement.fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each axis the two bits of a fixed word are 0 and 1 or 1 and 0, which are the codes 1 and 2.

This combines Omega.ClosedWord.Point.complement_eq_self_iff and Omega.ClosedWord.Point.complement_eq_self_iff_code.

**Theorem 1.3 (The eight words that satisfy the law of excluded middle).**

$${(\forall x, \left(\operatorname{join}\left(x, \operatorname{compl}\left(x\right)\right) = 63 \Leftrightarrow {(\forall i, \operatorname{high}\left(x, i\right) = \operatorname{low}\left(x, i\right))}\right) \land \left(\operatorname{code}\left(\operatorname{join}\left(x, \operatorname{compl}\left(x\right)\right)\right) = 63 \Leftrightarrow \left(\left(\left(\left(\left(\left(\left(\operatorname{code}\left(x\right) = 0 \lor \operatorname{code}\left(x\right) = 3\right) \lor \operatorname{code}\left(x\right) = 12\right) \lor \operatorname{code}\left(x\right) = 15\right) \lor \operatorname{code}\left(x\right) = 48\right) \lor \operatorname{code}\left(x\right) = 51\right) \lor \operatorname{code}\left(x\right) = 60\right) \lor \operatorname{code}\left(x\right) = 63\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/SignedBitComplement.join_full_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the first part 63 stands for the word with all six bits set, and in the second part it is the number of this word.

This combines Omega.ClosedWord.Point.join_complement_eq_top_iff and Omega.ClosedWord.Point.join_complement_eq_top_iff_code.

## References

- Truth anchor: `D5/S3/Algebra/SignedBitComplement.fixed_iff`
- Truth anchor: `D5/S3/Algebra/SignedBitComplement.involution_exchanges_and_or`
- Truth anchor: `D5/S3/Algebra/SignedBitComplement.join_full_iff`
