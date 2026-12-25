# Strict Response Signs on Finite Cuts

## Abstract

The signs of the off-diagonal entries of a matrix with zero row sums can be classified by testing singleton and two-point cuts.

**Definition 1.1 (Cut vector).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.cutVector`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/SmallCutSign.cutVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A cut gives input +1 on its chosen side and −1 on the complement.

**Definition 1.2 (Adjusted response).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.adjusted`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/SmallCutSign.adjusted` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply the matrix response at each row by the sign at that row.

**Definition 1.3 (Strict cut test).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.passes`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/SmallCutSign.passes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every two adjusted responses at distinct indices must have strictly positive product. A zero response precludes success when there is another index.

**Definition 1.4 (Common strict sign).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.commonStrictSign`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/SmallCutSign.commonStrictSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entries off the diagonal are either all strictly negative or all strictly positive.

**Theorem 1.5 (Singleton and two-point characterization).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.cut_sign_iff`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/SmallCutSign.cut_sign_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a square matrix over a linearly ordered commutative ring with zero row sums, all proper nonempty cuts pass exactly when the entries off the diagonal have a common strict sign. It suffices to test the proper nonempty cuts with at most two points on the positive side.

A singleton test makes the off-diagonal entries in its column nonzero and opposite in sign to its diagonal. If two diagonal entries had opposite signs, the cut consisting of those indices would give one strictly positive and one strictly negative adjusted response. When that pair is the whole carrier, its two row sums already rule out the proposed opposite signs.

In the converse direction each adjusted response is minus twice the sum of entries in its row across the cut. The sum has at least one term for each row because the cut is proper and nonempty. Both empty and singleton carriers satisfy the criterion vacuously, and a two-point carrier needs only singleton tests.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.adjusted`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.commonStrictSign`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.cutVector`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.cut_sign_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SmallCutSign.passes`
