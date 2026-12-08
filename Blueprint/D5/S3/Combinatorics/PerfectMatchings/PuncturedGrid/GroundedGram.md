# Grounded incidence minors and the face determinant

## Abstract

Cauchy–Binet turns the sum of squared grounded incidence minors into a determinant on the punctured face rectangle.

**Definition 1.1 (Remaining bounded faces).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.LiveFace`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.LiveFace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a bounded face z, take the subtype of all bounded faces unequal to z.

**Definition 1.2 (Signed grounded dual incidence).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedIncidence`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedIncidence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer matrix has rows indexed by black labels and columns indexed by live faces. A row entry is the indicator that the column is the first dual endpoint minus the indicator that it is the second. The exterior and z have no columns.

**Definition 1.3 (Unit face adjacency).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.FaceAdjacent`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.FaceAdjacent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two bounded faces are adjacent exactly when the sum of the natural distances between their row coordinates and between their column coordinates is one.

**Definition 1.4 (Decidable adjacency of faces).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.instDecidableFaceAdjacent`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.instDecidableFaceAdjacent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any pair of bounded faces the unit-distance test gives a decision for FaceAdjacent.

**Definition 1.5 (Punctured face graph).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.puncturedGrid`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.puncturedGrid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each z the simple graph on LiveFace z joins two vertices when their underlying face indices satisfy FaceAdjacent.

**Definition 1.6 (Decidable punctured face graph).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.instDecidableRelLiveFaceAdjPuncturedGrid`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.instDecidableRelLiveFaceAdjPuncturedGrid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The adjacency relation of puncturedGrid z is decidable on every pair of live faces by testing FaceAdjacent on their underlying indices.

**Definition 1.7 (Row sets of the required size).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.SquareLabels`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.SquareLabels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a hole z, take the finite subsets of black labels with cardinality equal to the number of live faces.

**Definition 1.8 (Square grounded incidence minor).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinor`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a set S of the required size and bijective enumerations of S and of the live faces by the same initial finite ordinal, take the integer submatrix of groundedIncidence z with those rows and columns in the given orders.

**Definition 1.9 (Squared determinant weight).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinorWeight`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinorWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each square row set, take the square of the determinant of its grounded minor using the canonical finite enumerations of the row set and the live faces.

**Theorem 1.10 (Squared weight is independent of enumerations).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinor_det_sq_eq_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinor_det_sq_eq_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every square row set and every pair of row and face enumerations used by groundedMinor, its squared determinant equals groundedMinorWeight of the row set. Reindexing can change the determinant by a sign, which disappears after squaring.

**Theorem 1.11 (Sum of weights equals the grounded face determinant).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.sum_groundedMinorWeight_eq_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.sum_groundedMinorWeight_eq_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each hole z, sum groundedMinorWeight over every square row set. The result is the integer determinant of four times the identity minus the adjacency matrix of puncturedGrid z. Cauchy–Binet evaluates the sum as the grounded incidence Gram determinant. Each live face contributes four diagonal incidences, and each shared side of adjacent live faces contributes minus one off the diagonal.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.FaceAdjacent`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.LiveFace`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.SquareLabels`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedIncidence`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinor`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinorWeight`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.groundedMinor_det_sq_eq_weight`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.instDecidableFaceAdjacent`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.instDecidableRelLiveFaceAdjPuncturedGrid`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.puncturedGrid`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.sum_groundedMinorWeight_eq_det`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding](GridEncoding.md)
- Dependency: [D5/S3/Quantum/Schatten/CompoundMatrices](../../../Quantum/Schatten/CompoundMatrices.md)
