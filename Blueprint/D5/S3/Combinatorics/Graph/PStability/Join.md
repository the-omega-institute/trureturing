# Universal vertices and realization fibers

## Abstract

Adjoining prescribed universal vertices preserves the fixed-label upward ratio.

The padded vertex set is a disjoint sum. Every pair involving a new vertex is an edge. Restriction to the old vertices recovers a realization of the original degree vector. An upward perturbation involving a new label would force a degree above the maximum.

**Definition 1.1 (Vertex degree).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.vertexDegree`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.vertexDegree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the neighbors of a vertex on the finite label type.

**Theorem 1.2 (Maximum degree).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.vertexDegree_lt_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Join.vertexDegree_lt_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Looplessness removes the vertex itself from its neighbor set.

**Definition 1.3 (Universal join).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.universalJoin`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.universalJoin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep the old edges and connect every pair of distinct vertices that includes a new label.

**Definition 1.4 (Padded degrees).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.paddedDegree`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.paddedDegree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add the number of new labels to the old degrees. Each new vertex has degree one less than the total number of labels.

**Definition 1.5 (Realization fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.Realization`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.Realization` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The fiber consists of simple graphs with the specified degree at every label.

**Definition 1.6 (Graphic vectors).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.Graphic`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.Graphic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A vector is graphic when its realization fiber is inhabited.

**Definition 1.7 (Restriction and padding).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.realizationEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.realizationEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restriction to the old labels and the universal join are inverse maps on the two fibers.

**Definition 1.8 (Realization count).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the fixed-label graphs in the fiber.

**Theorem 1.9 (Invariance of realization counts).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount_paddedDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount_paddedDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The restriction equivalence preserves cardinality for every degree vector.

**Theorem 1.10 (Positive count and graphicness).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount_pos_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount_pos_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite realization fiber has positive cardinality exactly when it is inhabited.

**Definition 1.11 (Unordered perturbation pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.vertexPairs`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.vertexPairs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the off-diagonal unordered pairs of distinct labels.

**Definition 1.12 (Upward perturbation).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.raisePair`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.raisePair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Increase the degree by one at each label in the selected pair.

**Definition 1.13 (Total upward count).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.upwardSum`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.upwardSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the perturbed realization counts over all unordered distinct pairs.

**Definition 1.14 (Upward ratio).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.upwardRatio`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/Join.upwardRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide the upward count by the realization count in the rationals.

**Theorem 1.15 (Invariance of upward counts).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.upwardSum_paddedDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Join.upwardSum_paddedDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Old pairs contribute equally by restriction. Pairs touching a new label yield empty fibers by the maximum degree bound.

**Theorem 1.16 (Invariance of the upward ratio).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/Join.upwardRatio_paddedDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/Join.upwardRatio_paddedDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a graphic vector the numerator and denominator are preserved and both base counts are positive.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.Graphic`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.Realization`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.paddedDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.raisePair`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount_paddedDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.realizationCount_pos_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.realizationEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.universalJoin`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.upwardRatio`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.upwardRatio_paddedDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.upwardSum`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.upwardSum_paddedDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.vertexDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.vertexDegree_lt_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/Join.vertexPairs`
