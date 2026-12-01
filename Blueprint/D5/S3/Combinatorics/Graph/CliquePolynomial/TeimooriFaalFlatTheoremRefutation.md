# A glued-octahedron counterexample to Theorem 3.3

## Abstract

Two octahedra sharing one vertex form a connected flat K₄-free graph whose clique polynomial has a nonreal zero.

**Definition 1.1 (Theorem 3.3 of On Clique Roots of Flat Graphs).**

$$claim \Leftrightarrow (\forall (V : Type), [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)] (\operatorname{SimpleGraph.CliqueFree}\left(G, 4\right)) \Rightarrow ((\operatorname{IsFlat}\left(G\right)) \Rightarrow (\forall (z : \mathbb{C}), (\operatorname{Polynomial.aeval}\left(z, \operatorname{cliquePoly}\left(G\right)\right) = 0) \Rightarrow (\operatorname{Complex.im}\left(z\right) = 0))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.claim` (`✓ std3`).

*Citation.* H. Teimoori Faal (2021). *On Clique Roots of Flat Graphs*. DOI: [10.48550/arXiv.2112.09721](https://doi.org/10.48550/arXiv.2112.09721). URL: <https://arxiv.org/abs/2112.09721v1>.

*Commentary.*

Theorem 3.3 on page 5 asserts that every finite simple K₄-free flat graph has only clique roots. Definition 2.2 calls a graph flat when every edge belongs to at most two triangles. Equation (1) counts cliques by size, including one empty clique. The paper calls a real zero a clique root, so the claim requires every complex zero to have imaginary part zero. The theorem permits disconnected graphs. Question 4.1 on page 6 asks for an algorithmic proof of it.

**Theorem 1.2 (Two octahedra sharing a vertex).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* H. Teimoori Faal (2021). *On Clique Roots of Flat Graphs*. DOI: [10.48550/arXiv.2112.09721](https://doi.org/10.48550/arXiv.2112.09721). URL: <https://arxiv.org/abs/2112.09721v1>.

*Commentary.*

Take complete tripartite graphs with parts {0,1}, {2,3}, {4,5} and {0,6}, {7,8}, {9,10}. They share vertex 0 and their union is connected. Every clique of size at least two lies in one copy. For each edge, the two vertices in the third part of its copy complete exactly two triangles. The clique counts in sizes zero through three are 1, 11, 24, and 16. The three parts preclude larger cliques.

The cubic discriminant is −1664. A real splitting would express it as a square, so the clique polynomial has a nonreal complex zero. This refutes Theorem 3.3 even under connectedness and rules out a sound algorithmic proof as asked for in Question 4.1. The shared vertex is a cut vertex. Its neighborhood consists of two disjoint four-cycles, which the partition in the paper's proof omits.

Direct clique counts also give smaller counterexamples. A triangle and an isolated vertex give the coefficients (1, 4, 3, 1) and discriminant −31 on four vertices. Two disjoint triangles give (1, 6, 6, 2) and −108 on six vertices, with no isolated vertices. An octahedron with a pendant edge gives (1, 7, 13, 8) and −107 on seven vertices. It is connected and the pendant edge lies in zero triangles. An octahedron and a triangle sharing one vertex give (1, 8, 15, 9) and −279 on eight vertices. It is connected with one triangle on each edge of the added triangle and two on each octahedron edge. The Lean declaration uses the eleven-vertex witness.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatCliqueRoots](TeimooriFaalFlatCliqueRoots.md)
