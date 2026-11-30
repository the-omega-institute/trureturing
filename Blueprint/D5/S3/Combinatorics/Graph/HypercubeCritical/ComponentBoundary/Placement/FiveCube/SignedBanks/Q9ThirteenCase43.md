# The thirteen-pure rank-two star

## Abstract

A five-leaf star with two red Huang modes forces an odd overfull receiver.

**Theorem 1.1 (The Case 43 layout is impossible).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43.no_case43`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43.no_case43` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This branch of the 258-vertex reduction in Hong, Wu and Xia’s Problem 2 has three mixed transverse masks. The blue signed rows give those masks a common chosen free-word support. A free translation sends one common point to zero. The distance-two restrictions then confine both red fields to the five neighbours of the all-ones free word. https://arxiv.org/html/2610.09483v1#Thmproblem2

The signed free-cube row at the centre is the sum of the leaf coefficients. The row at a double flip is the difference of the two corresponding coefficients, up to sign. Hence the six tested neighbour counts depend only on the multiset of the five signed coefficient pairs. This symmetric power is the orbit space for the action of the five free-axis permutations.

The red mask forces all four linear forms to occur. The finite check on that symmetric power gives a receiver with an odd number of red neighbours greater than three. Cubic regularity fixes the degree at three inside the component, and the Huang eigenvector forces even degree outside.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43.no_case43`
