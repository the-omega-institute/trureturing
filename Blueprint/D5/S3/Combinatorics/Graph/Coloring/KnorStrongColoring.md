# Strong edge coloring at order ten

## Abstract

An induced matching of three edges determines the planted form of every cubic order-ten graph with a strong six-coloring.

**Theorem 1.1 (The induced matching bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring.cubic_inducedMatching_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring.cubic_inducedMatching_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite simple cubic graph of order n, an induced matching of s edges satisfies 10s ≤ 3n. Its 2s endpoints each send two edges to the complement, which has total degree 3(n − 2s).

**Theorem 1.2 (The planted presentations).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring.orderTen_planted_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring.orderTen_planted_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every simple cubic graph on ten vertices with a strong coloring in at most six colors is isomorphic to a presentation formed by choosing one of three patterns and one of fifteen perfect matchings. A class of three edges saturates the cross-edge bound. Its six endpoints subdivide a loopless cubic multigraph on four vertices. Opposite edge multiplicities agree and the three multiplicities incident to one vertex sum to three. Relabeling reduces the multiplicities to (3,0,0), (2,1,0), and (1,1,1). Pairing the six subdividers restores the matching.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring.cubic_inducedMatching_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring.orderTen_planted_classification`
