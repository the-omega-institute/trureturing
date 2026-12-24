# Directed Overwrite Rectangles in an Eight-Point Set

## Abstract

Count distinct opposite-overwrite output rectangles by ordered parallel directed edge pairs and determine their sharp eight-point bound.

Fix two words d and x in a product of possibly different coordinate alphabets. They may differ only on a subset of the axes. A rectangle consists of four labeled outputs of opposite compositions of two coordinate overwrite operations, evaluated at d and x. Its four vertices must be distinct. When counting rectangles in a finite set E, two operation pairs with identical four labeled outputs are counted only once.

**Definition 1.1 (Coordinate replacement).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.replace`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.replace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Copy the coordinates of the prescribed word into the selected positions and retain the remaining positions of the original word.

**Definition 1.2 (Agreement on a support).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.agrees`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.agrees` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every coordinate of the selected support agrees with the prescribed word.

**Definition 1.3 (Directed edge sources).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.edges`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.edges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A source belongs to E, agrees with d on the support, and remains in E after replacing the support by x. For a nonempty support of differing coordinates, the target is distinct from the source.

**Definition 1.4 (Direction edge count).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.k`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.k` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number of source vertices of the directed edges in the support.

**Theorem 1.5 (Disjoint endpoint bound).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.edge_matching_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.edge_matching_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty support of differing coordinates, twice the edge count is at most the cardinality of E.

Replacement is injective on words agreeing with d on the support, because all overwritten coordinates already have prescribed values. Every target agrees with x there, so the source and target sets are disjoint. Both sets lie in E.

**Theorem 1.6 (Partial overlap with a saturated support).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.partial_overlap_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.partial_overlap_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a nonempty support s of differing coordinates has twice its edge count equal to the cardinality of E, then the edge count for any support t that meets s without containing s is zero.

Saturation partitions E into lower and upper endpoints, which on s agree either entirely with d or entirely with x. A t-edge touching a coordinate of s must move from lower to upper. If it leaves another coordinate of s unchanged, it cannot be such an edge.

**Theorem 1.7 (Transport across a saturated support).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.disjoint_edge_double`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.disjoint_edge_double` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the support s is saturated as above and t is disjoint from s, the t-edge count is twice the count for the union of s and t.

Every point can be moved to its partner obtained by replacing the coordinates of s. In the set of t-edge sources, the lower s-part is exactly the source set for the union support. The upper part is its bijective image under s-replacement because disjoint replacements commute. The two parts are disjoint.

**Definition 1.8 (Differing input coordinates).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.active`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.active` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite set of indices at which d and x have unequal coordinates.

**Definition 1.9 (Valid displacement supports).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.directions`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.directions` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All nonempty subsets of the differing input coordinates.

**Definition 1.10 (Realizable labeled rectangles).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.Rectangles`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.Rectangles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The type of injective four-output functions with vertices in E that equal the outputs of opposite compositions of coordinate overwrites at d and x.

**Definition 1.11 (Equivalent edge-pair description).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.rectangleEquiv`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.rectangleEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A realizable rectangle is in bijection with a valid support and an ordered pair of distinct directed edge sources for that support. To construct a rectangle from two edge sources, both operations retain the support and write the corresponding edge-source coordinate on the complement. The two distinct edge sources give different written values on at least one complementary coordinate. Conversely, the frozen separation criterion implies a nonempty support of active jointly retained coordinates. The two outputs at d give the sources and the outputs at x replace precisely that support. The output function determines both sources and the support.

**Theorem 1.12 (Exact distinct-rectangle count).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite axis type, sum k(s)·(k(s)−1) over the valid supports s to obtain the cardinality of the realizable labeled rectangles.

Use the edge-pair equivalence and the cardinality of a dependent sum. A set of k edges has k(k−1) ordered distinct edge pairs.

**Definition 1.13 (Distance-dependent upper limit).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.eightBound`

*Formalization.* `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.eightBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For input Hamming distances zero, one, two and three, the bounds are 0, 12, 26 and 42 respectively. Only those distances are claimed.

**Theorem 1.14 (Eight-point upper bound).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles_le_eight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles_le_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite axis type, the number of realizable rectangles in a set of at most eight points is at most the distance-dependent bound when the two initial words differ at no more than three coordinates. Extra agreeing axes are permitted.

Each direction contributes at most twelve. If no direction attains four edges, every direction contributes at most six and the number of nonempty supports is two to the Hamming distance minus one. Otherwise a direction s with four edges saturates E. Partial overlaps contribute zero. Each nonempty support t disjoint from s can be grouped with its union with s, whose edge count is half as large. Each such pair contributes at most fourteen. At most two active axes remain. If there are two, their joint support contributes at most two unless it too saturates E. In that case the two singleton directions are excluded by its saturation. Together with the saturated support itself, these cases give the stated bounds.

**Theorem 1.15 (All four bounds are attained).**

Lean statement: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles_eight_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles_eight_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every three-element axis type and nontrivial coordinate alphabets, and every pair of prescribed inputs, there is a set E of exactly eight points reaching the corresponding bound.

For each axis choose a two-value subset containing both input values when they differ, and choose a second value when they agree. Their full product has eight points. For any valid support s its directed edge count is two raised to three minus the cardinality of s. Sum the ordered-distinct-pair counts by support size.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.Rectangles`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.active`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.agrees`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles_eight_attained`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.card_rectangles_le_eight`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.directions`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.disjoint_edge_double`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.edge_matching_bound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.edges`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.eightBound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.k`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.partial_overlap_empty`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.rectangleEquiv`
- Truth anchor: `D5/S3/Combinatorics/Hamming/OverwriteEightPoint.replace`
- Dependency: [D5/S3/Algebra/CoordinateOverwriteCorners](../../Algebra/CoordinateOverwriteCorners.md)
