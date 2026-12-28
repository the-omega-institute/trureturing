# Traces on the six permutations of three letters

## Abstract

Traces at three permutations of three letters give the moments of each block up to the factors three and six, while the ordinary traces of all powers do not separate the blocks.

Let E be the identity matrix of size six, whose rows are indexed by the permutations of three letters. Q is the projection to the part of the space that belongs to the irreducible representation of dimension two, T, U and V are the right translations by the transpositions of the first two, of the last two and of the outer two letters, X = 3 Q (E + T), Y = 6 (E - Q), A = T + 2 U and C = T + U + V. X, Y, A and C are integer matrices.

For the last two theorems let R be a commutative ring. For values a and b on the two one-dimensional parts and a moment w of the block of size two let one(a, b, w) = a + b + 2w, swap(a, b) = a - b and cyc(a, b, w) = a + b - w. These are the traces at the identity, at a transposition and at a three-cycle. The two theorems are identities in R and do not claim that an operator has these traces.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Equal traces of operators in different blocks).**

$$\left(\left({(\forall a, b, n, \operatorname{tr}\left(\left(a \cdot E + b \cdot X\right)^{n}\right) = 4 \cdot a^{n} + 2 \cdot \left(a + 6 \cdot b\right)^{n} \land \operatorname{tr}\left(\left(a \cdot E + b \cdot Y\right)^{n}\right) = 4 \cdot a^{n} + 2 \cdot \left(a + 6 \cdot b\right)^{n})} \land {(\forall s, t, \operatorname{det}\left(s \cdot E - t \cdot X\right) = s^{4} \cdot \left(s - 6 \cdot t\right)^{2} \land \operatorname{det}\left(s \cdot E - t \cdot Y\right) = s^{4} \cdot \left(s - 6 \cdot t\right)^{2})}\right) \land Q \cdot X = X\right) \land Q \cdot Y = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces.equal_traces_of_different_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

X acts in the part of dimension four and Y in its complement of dimension two, and tr is the trace. The Lean statement uses three times Q in place of Q.

These are Omega.ThreeLetterTranslations.trace_powers, det_inside_outside and projection_times.

**Theorem 1.2 (The characteristic polynomials of two sums of transpositions).**

$${(\forall s, t, \operatorname{det}\left(s \cdot E - t \cdot A\right) = \left(s^{2} - 9 \cdot t^{2}\right) \cdot \left(s^{2} - 3 \cdot t^{2}\right)^{2} \land \operatorname{det}\left(s \cdot E - t \cdot C\right) = s^{4} \cdot \left(s^{2} - 9 \cdot t^{2}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces.transposition_sums_characteristic_polynomials` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinants are homogeneous of degree six in s and t. For t = 1 they are the characteristic polynomials of A and of C.

These are Omega.ThreeLetterTranslations.det_twoSwaps and det_threeSwaps.

**Theorem 1.3 (Three traces give the moments of all blocks up to the factors three and six).**

$${(\forall a, b, w, \left(\operatorname{one}\left(a, b, w\right) - \operatorname{cyc}\left(a, b, w\right) = 3 \cdot w \land \operatorname{one}\left(a, b, w\right) + 2 \cdot \operatorname{cyc}\left(a, b, w\right) + 3 \cdot \operatorname{swap}\left(a, b\right) = 6 \cdot a\right) \land \operatorname{one}\left(a, b, w\right) + 2 \cdot \operatorname{cyc}\left(a, b, w\right) - 3 \cdot \operatorname{swap}\left(a, b\right) = 6 \cdot b)}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces.block_moments_from_three_traces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The moment w is multiplied by three and the values a and b by six, so no division is needed.

This is Omega.ThreeTraces.recover.

**Theorem 1.4 (The discriminant of the block from traces).**

$${(\forall a, b, s, t, 6 \cdot \left(\operatorname{one}\left(a^{2}, b^{2}, s^{2} + t^{2}\right) - \operatorname{cyc}\left(a^{2}, b^{2}, s^{2} + t^{2}\right)\right) - \left(\operatorname{one}\left(a, b, s + t\right) - \operatorname{cyc}\left(a, b, s + t\right)\right)^{2} = 9 \cdot \left(s - t\right)^{2})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces.block_discriminant_from_traces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The values a and b cancel. s and t are the two values of the block.

This is Omega.ThreeTraces.discriminant.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces.block_discriminant_from_traces`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces.block_moments_from_three_traces`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces.equal_traces_of_different_blocks`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces.transposition_sums_characteristic_polynomials`
