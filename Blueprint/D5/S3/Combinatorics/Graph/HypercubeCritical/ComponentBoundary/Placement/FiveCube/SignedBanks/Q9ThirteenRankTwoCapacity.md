# Even-layer capacity from two signed star fields

## Abstract

Five ternary leaf labels bound the even layer in two thirteen-pure layouts.

**Theorem 1.1 (Selected supports in Cases 33 and 51 have total size at most 127 and 124).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenRankTwoCapacity.capacity_of_supports`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenRankTwoCapacity.capacity_of_supports` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed transverse equation assigns a linear form in two ternary variables to each red bank. The five free leaves carry one pair of coefficients each. An odd transverse bank sees the sum of those coefficients at the centre and a difference at each two-leaf receiver.

Coordinate permutations preserving the two distinguished free axes act on the labels through S₂ × S₃ and preserve the forbidden displacements. The three mixed blue banks carry the same free support, so each blue word in those banks needs clearance at all three masks. A Lean kernel computation bounds the two selected supports after this intersection.

A 258-vertex candidate consists of two cubic bipartite components and requires 129 vertices on each parity layer. The two capacities fall below this requirement for the corresponding star layouts in Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenRankTwoCapacity.capacity_of_supports`
