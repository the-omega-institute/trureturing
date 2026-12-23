# The order of a finite group with two heights

## Abstract

Coordinate fibers bound the order of a finite group with two positive heights.

**Theorem 1.1 (A linear bound in the number of elements of upper height).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality.card_le_fourteen_of_two_heights`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality.card_le_fourteen_of_two_heights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a finite abelian group with a finite family of coordinate homomorphisms into additive groups. Suppose a natural-valued height vanishes at zero and takes one of the values k and 2k at every nonzero element, where k is positive. For each element, require the sum of its height and its inverse's height to equal the number of nonzero coordinates. If b is the number of elements of height 2k and b is at least two, then the order of G is at most 14 times b plus 14.

For a weight of sum zero, each coordinate contributes the negative of the sum of squared weights aggregated over its fibers. Centering an integer weight by multiplying by the group order and subtracting its total gives a quadratic upper bound with integer coefficients. Weighting zero and the support of the symmetrized upper-height indicator gives the order bound for b at least three. When b equals two and that support has four elements, the sum of the two upper-height elements gives additional edges for the quadratic estimate.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality.card_le_fourteen_of_two_heights`
