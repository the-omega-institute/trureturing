# Binary rectangular adjacency at shifted gcd two

## Abstract

The zero-padded path recurrence identifies the binary rectangular adjacency kernel at shifted gcd two.

**Definition 1.1 (Binary adjacency of a path).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathEnd`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathEnd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a path with q vertices indexed by Fin q, take the linear endomorphism on functions into the field with two elements given by multiplication by the path adjacency matrix.

**Definition 1.2 (A path vector with zero boundary values).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At a natural position b between one and q inclusive, return the coordinate of the vector at zero-based index b − 1. Return zero at every other position.

**Theorem 1.3 (Path padding at the left boundary).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every vector on Fin q, its one-based zero padding at natural position zero is zero.

**Theorem 1.4 (Path padding on the path).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every vector on Fin q and every index i in Fin q, evaluating its padding at position i.val + 1 returns the value of the vector at i.

**Theorem 1.5 (Path padding at the right boundary).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every vector on Fin q, its zero padding at position q + 1 is zero.

**Theorem 1.6 (The path operator reads two neighboring values).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathEnd_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathEnd_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a zero-based index i in Fin q, pathEnd q applied to a binary vector equals the sum of its padded values at positions i.val and i.val + 2.

**Definition 1.7 (Binary adjacency of the full rectangle).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For dimensions p and q, multiply a binary function on Fin p times Fin q by the adjacency matrix of the Cartesian product of the two paths.

**Theorem 1.8 (Rectangular adjacency separates by coordinate).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each pair (i, j), gridEnd applied to a binary grid function is the sum of pathEnd p on the section with j fixed, evaluated at i, and pathEnd q on the section with i fixed, evaluated at j.

**Definition 1.9 (Indicator of odd one-based face coordinates).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a pair of face indices, this binary vector is the product of the indicators that the first and second indices are odd in one-based coordinates.

**Theorem 1.10 (Pointwise values of the odd-coordinate indicator).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any (i, j) in Fin p times Fin q, the value is one if i.val + 1 and j.val + 1 are both odd, and zero otherwise.

**Theorem 1.11 (The indicator is nonzero in a nonempty rectangle).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive p and positive q, the odd-coordinate indicator is nonzero. Its value at the first face in both coordinates is one.

**Theorem 1.12 (Odd side lengths give a kernel vector).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_oddOdd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_oddOdd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If p and q are both odd, gridEnd p q maps gridOddOdd p q to zero. In each path direction the two neighboring indicator values sum to zero with the specified padding.

**Theorem 1.13 (The full kernel at shifted gcd two).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_apply_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_apply_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the gcd of p + 1 and q + 1 equals two, a binary function on Fin p times Fin q is killed by gridEnd p q exactly when it is a scalar multiple of gridOddOdd p q over the field with two elements.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_apply`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_apply_eq_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridEnd_oddOdd`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd_apply`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.gridOddOdd_ne_zero`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathEnd`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathEnd_apply`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_boundary`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_succ`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.pathPad_zero`
