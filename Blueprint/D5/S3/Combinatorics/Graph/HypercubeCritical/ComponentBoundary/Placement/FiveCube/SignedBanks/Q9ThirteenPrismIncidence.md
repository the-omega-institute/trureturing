# The thirteen-pure red prism

## Abstract

A pair of synchronized three-leaf stars gives a capacity contradiction in the thirteen-pure branch of Q9.

**Theorem 1.1 (The two-colour prism layout is impossible).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPrismIncidence.no_prism`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPrismIncidence.no_prism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This layout occurs in the five-free-axis reduction of the 258-vertex branch of Hong, Wu and Xia’s Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

The red transverse support consists of two three-leaf stars joined along the fourth transverse coordinate. Each exterior square corner has only two possible red neighbours. Exterior evenness equates the full free-word supports of the incident leaves, so permutations of the three leaf axes preserve the red component.

A centre sees either zero or three leaves. Centres that see zero form a closed balanced cubic subset, because a centre already meeting three leaves has no other red neighbours. An axis without edges forces this subset to be empty by the uniform direction count. The two centres therefore have no free edges and no edges joining each other. Adding these four equalities to the incidence rows gives a checked integer contradiction.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPrismIncidence.no_prism`
