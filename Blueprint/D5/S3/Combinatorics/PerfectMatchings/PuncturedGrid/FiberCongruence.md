# Matching fibers and squared dual minors

## Abstract

The partition by dual labels expresses the board matching count modulo eight as twice a sum of squared grounded incidence minors.

**Definition 1.1 (Bounded faces available to dual assignments).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.BoundedFacesExceptHole`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.BoundedFacesExceptHole` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a fixed hole z, take the subtype of bounded face indices different from z.

**Definition 1.2 (Supported bijections on complementary labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.PrimalSupported`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.PrimalSupported` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set S of black labels, take the subtype of bijections from the labels in its complement onto the primal vertices that send every label to one of its two primal endpoints.

**Definition 1.3 (Supported bijections on dual labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.DualSupported`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.DualSupported` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a given hole z and finite set S of black labels, take the subtype of bijections from the labels in S onto the bounded faces other than z that send each label to one of its two dual endpoints.

**Definition 1.4 (Label sets of a square dual minor).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.SquareLabels`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.SquareLabels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each z, take the finite subsets of black labels of cardinality equal to the number of bounded faces other than z.

**Definition 1.5 (Grounded minor for a matching fiber).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.groundedMinor`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.groundedMinor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a square label set S and bijective enumerations of its labels and of the bounded faces other than z by the same initial finite ordinal, restrict the integer grounded incidence matrix to those rows and columns in the given orders.

**Definition 1.6 (Primal nullity of a label set).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalNullity`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalNullity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a square label set S, this is the dimension over the field with two elements of EvenEdgesOn on the complement of S.

**Definition 1.7 (Dual nullity with the hole grounded).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.dualNullity`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.dualNullity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a square label set S and hole z, this is the dimension over the field with two elements of HoleFacePotentialKernel on S at z.

**Definition 1.8 (Alternate primal endpoint).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalAlternate`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalAlternate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Relative to a reference supported primal bijection on the complement of S, each label's alternate is the primal endpoint other than its reference value, encoded as an optional vertex.

**Definition 1.9 (Alternate live dual endpoint).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.dualAlternate`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.dualAlternate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Relative to a reference supported dual bijection on S, take the other dual endpoint at each label when it is a bounded face distinct from z. The exterior or the deleted face gives none.

**Definition 1.10 (Square binary primal incidence).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalMatrix`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a bijection from the primal index type to the complementary labels, index the rows by this bijection and the columns by primal vertices. Each entry is the sum over the field with two elements of the indicators that the column is the first or the second primal endpoint of its row's label.

**Theorem 1.11 (Matching count from the grounded row minors).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.card_boardMatching_modEq_two_sum_det_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.card_boardMatching_modEq_two_sum_det_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a hole z. Choose a bijective enumeration for every square set of dual labels S, one for the remaining bounded faces, and a bijection from the primal vertices to the complementary labels for each S. For every supported primal or dual reference bijection, assume there is an equivalence from its binary incidence kernel to EvenEdgesOn on the complement of S or HoleFacePotentialKernel on S at z, respectively. For every S, assume that dual nullity zero forces every vector in the right kernel of its enumerated primal matrix to be constant, and that dual nullity zero is equivalent to the binary reduction of its grounded minor having nonzero determinant. Then the natural cardinality of the perfect matching subgraphs of boardGraph z, cast to the integers, is congruent modulo eight to twice the sum over S of the squares of the integer determinants of the enumerated grounded minors.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.BoundedFacesExceptHole`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.DualSupported`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.PrimalSupported`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.SquareLabels`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.card_boardMatching_modEq_two_sum_det_sq`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.dualAlternate`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.dualNullity`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.groundedMinor`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalAlternate`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalMatrix`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.primalNullity`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding](GridEncoding.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness](GridExactness.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram](GroundedGram.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel](MatchingKernel.md)
