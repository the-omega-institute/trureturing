# Laplacian-cospectral mates of unlabeled cographs

## Abstract

The proportion of unlabeled cographs with a Laplacian-cospectral cograph mate tends to one.

Manna, Mandal and Tura, arXiv:2611.06981v1, printed p. 23, Open Problem 14.7, first sentence, asks “Do almost all cographs have a Laplacian-cospectral (equivalently, by Corollary 9.2(c), distance Laplacian-cospectral) mate?” A cograph is a finite simple graph with no induced path on four vertices. At each order the measure is uniform on graph isomorphism classes. A mate lies in the indicated population and is nonisomorphic to the original graph.

**Theorem 1.1 (Ordinary and distance Laplacian cospectrality at fixed connected order).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality.distanceLaplacian_charpoly_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality.distanceLaplacian_charpoly_eq_iff` (`✓ std3`). ∎

*Citation.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=18>.

*Commentary.*

For any two connected cographs on n vertices, equality of the distance-Laplacian characteristic polynomials over the integers is equivalent to equality of the ordinary Laplacian characteristic polynomials over the integers. Here the distance Laplacian is the diagonal of the row sums of the native shortest-path matrix minus that matrix. The connected cograph distance formula gives DL = 2nI − 2J − L. Both Laplacians vanish on the constant line. On the quotient by that line their operators differ by the reflection x ↦ 2n − x. The determinant identity removes one copy of the constant-line factor and preserves all other multiplicities. The survey gives the spectrum formula in Theorem 9.1 on printed p. 17 and the fixed-order equivalence in Corollary 9.2(c) on printed p. 18.

**Theorem 1.2 (Vanishing singleton proportions).**

$$\forall \varepsilon : \mathbb{R}, 0 < \varepsilon \Rightarrow \exists N : \mathbb{N}, 2 \leq N \land (\forall n : \mathbb{N}, N \leq n \Rightarrow (\lvert B\left(n\right) \rvert < \varepsilon \cdot \lvert C\left(n\right) \rvert \land \lvert S\left(n\right) \rvert < \varepsilon \cdot \lvert K\left(n\right) \rvert \land \lvert T\left(n\right) \rvert < \varepsilon \cdot \lvert K\left(n\right) \rvert))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality.result` (`✓ std3`). ∎

*Resolves.* `Problems/manna-mandal-tura-2026-cograph-laplacian-cospectrality` (proved) by `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"manna-mandal-tura-2026-cograph-laplacian-cospectrality","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=23>.

*Commentary.*

C(n) is the set of all isomorphism classes at order n and K(n) is its connected subset. B(n) and S(n) are the singleton fibers of the integer ordinary Laplacian characteristic polynomial of the degree matrix minus the adjacency matrix in C(n) and K(n), respectively. T(n) is the singleton fiber population for the integer distance Laplacian in K(n). Cardinalities in the inequalities are cast to the reals. Both members of a connected comparison are connected.

The disjoint union of a triangle with a three-leaf star and the disjoint union of a three-vertex path with a paw are nonisomorphic disconnected cographs with the same Laplacian characteristic polynomial. More generally, for a at least three, take the clique of order a and the star of order a + 1. On the other side take the star of order a and the graph obtained by adjoining a universal vertex to a clique of order a − 1 and one isolated vertex. Adding a universal vertex shifts the factors off the constant line by one and adds a root at the new graph order. The products of the two component polynomials agree on both sides. At any rooted occurrence of the first unsigned seven-leaf hierarchy, replace it by the second with the same root operation. Disjoint sum preserves the polynomial by the block determinant product. Complementation reflects the spectrum on the quotient by constants, so join preserves equality as well. At each ancestor, an isomorphism would match the multiset of child isomorphism classes. Cancelling the unchanged children would force the replaced child and its replacement to be isomorphic. This propagates nonisomorphism to the root.

Each unordered hierarchy with n leaves and no unary vertices gives one connected class and one disconnected class for n at least two. If H(n) counts these hierarchies and A(n) counts those avoiding the fixed pattern, both ordinary Laplacian singleton proportions are bounded by A(n)/H(n). The root multiset series and the strict avoidance-radius argument follow Wang and Huang, Almost all cographs have a cospectral mate, arXiv:2507.16730v1, Section 3, especially Theorem 10. A binary-root product bound gives H(n) at least C/s^n for positive C and a point s between the two radii. Summability of A(n)s^n gives A(n)/H(n) tending to zero. Fixed-order polynomial transfer gives exactly the same singleton count for the connected distance Laplacian as for the connected ordinary Laplacian. This bounds the density of cographs determined by their ordinary Laplacian within the cograph population. The second sentence of Open Problem 14.7 asks which individual cographs are determined by their L-, Q-, D- or S-spectrum, a classification outside the scope of these bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality.distanceLaplacian_charpoly_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality.result`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CographDistanceCotree](../CographDistanceCotree.md)
