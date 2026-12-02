# A cyclic cubic factor of a domination polynomial

## Abstract

There is a finite connected simple graph on nine vertices whose domination polynomial has a monic irreducible cubic factor over ℚ with cyclic Galois group of order three.

**Theorem 1.1 (Realization on nine vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph` (`✓ std3`). ∎

*Resolves.* `Problems/cosme-alvarez-zenteno-2026-cyclic-cubic-domination-factor` (proved) by `D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cosme-alvarez-zenteno-2026-cyclic-cubic-domination-factor","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* José Luis Cosme-Álvarez and Adrián Zenteno (2026). *On the inverse Galois problem for domination polynomials*. DOI: [10.48550/arXiv.2611.37797](https://doi.org/10.48550/arXiv.2611.37797). URL: <https://arxiv.org/abs/2611.37797v1>.

*Commentary.*

Use the vertices 0 through 8 and the undirected edges (0,5), (0,6), (0,7), (1,6), (1,7), (1,8), (2,7), (3,8), (4,8), (5,7), (5,8) and (6,8). Every vertex is reachable from 0.

Set t = 1 + X and weight each dominating set S by X to the power |S|. Support 7 has leaf 2 and support 8 has leaves 3 and 4. An absent support forces its leaves to be chosen, and a chosen support leaves them free. Each free vertex gives a factor t. A block of k vertices from which a nonempty subset must be chosen gives a factor (t^k − 1).

With both supports chosen, the other seven vertices are free, giving X²t⁷. With only 7, vertices 3 and 4 are forced, 2 and 5 are free, and the set must meet {0,1,6}, giving X³t²(t³ − 1). With only 8, vertex 2 is forced, 1, 3 and 4 are free, and the set must meet {0,5,6}, giving X²t³(t³ − 1). With neither support, all three leaves are forced and the set must meet both {0,5} and {1,6}. Choices on these disjoint blocks are independent, giving X³(t² − 1)².

Adding the four contributions and expanding over ℚ gives the product of the monic cubic g = X³ + 5X² + 6X + 1 and X² + 4X³ + 7X⁴ + 4X⁵ + X⁶. The rational-root test leaves only 1 and −1, neither of which is a root. If r denotes the adjoined root of g, the cubic splits with roots r, −(r + 2)² and r² + 3r − 1. The adjoined-root field is therefore a splitting field of degree three. In characteristic zero g is separable, and a group of order three is cyclic.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph`
- Dependency: [D5/S3/Combinatorics/Graph/Domination/LeafSupportJoin](LeafSupportJoin.md)
