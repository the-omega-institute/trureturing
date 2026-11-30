# A cyclic cubic factor of a domination polynomial

## Abstract

A connected graph on nine vertices has an irreducible cubic factor of its domination polynomial whose Galois group is cyclic of order three.

**Theorem 1.1 (Realization on nine vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* José Luis Cosme-Álvarez and Adrián Zenteno (2026). *On the inverse Galois problem for domination polynomials*. DOI: [10.48550/arXiv.2611.37797](https://doi.org/10.48550/arXiv.2611.37797). URL: <https://arxiv.org/abs/2611.37797v1>.

*Commentary.*

Use the vertices 0 through 8 and the undirected edges (0,5), (0,6), (0,7), (1,6), (1,7), (1,8), (2,7), (3,8), (4,8), (5,7), (5,8) and (6,8). Every vertex is reachable from 0. Counting subsets that dominate the whole graph gives coefficients 0, 0, 1, 10, 36, 67, 64, 33, 9, 1 in ascending degree order.

Over ℚ the domination polynomial is the product of the monic cubic g = X³ + 5X² + 6X + 1 and X² + 4X³ + 7X⁴ + 4X⁵ + X⁶. The rational-root test leaves only 1 and −1, neither of which is a root. If r denotes the adjoined root of g, the cubic splits with roots r, −(r + 2)² and r² + 3r − 1. The adjoined-root field is therefore a splitting field of degree three. In characteristic zero g is separable, and a group of order three is cyclic.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph`
- Dependency: [D5/S3/Combinatorics/Graph/Domination/LeafSupportJoin](LeafSupportJoin.md)
