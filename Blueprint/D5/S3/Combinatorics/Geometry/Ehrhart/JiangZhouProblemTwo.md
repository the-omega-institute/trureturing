# Counting decompositions in graphical zonotopes

## Abstract

Exact ordered and unordered integral decomposition counts for Jiang–Zhou Problem 2.

**Definition 1.1 (The real graphical zonotope).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.zonotope`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.zonotope` (`✓ std3`).

*Citation.* Xinru Jiang and Yangbiao Zhou (2026). *h*-polynomial of graphical zonotope*. DOI: [10.48550/arXiv.2612.14165](https://doi.org/10.48550/arXiv.2612.14165). URL: <https://arxiv.org/abs/2612.14165v1>.

*Commentary.*

For a finite simple graph, sum the closed real segments joining the coordinate unit vectors at each edge. The empty Minkowski sum consists of the zero vector.

**Theorem 1.2 (Support of the edge product).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.support_graphPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.support_graphPolynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang and Yangbiao Zhou (2026). *h*-polynomial of graphical zonotope*. DOI: [10.48550/arXiv.2612.14165](https://doi.org/10.48550/arXiv.2612.14165). URL: <https://arxiv.org/abs/2612.14165v1>.

*Commentary.*

In the natural-coefficient edge product, the edge with endpoints u and v contributes the sum of their two variables. Each monomial in the expansion records the incidence counts of an assignment of edges to their endpoints. Taking the support makes each distinct incidence vector a single element, including vectors produced by several assignments.

**Theorem 1.3 (Real zonotope membership for integral exponents).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.nat_mem_zonotope_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.nat_mem_zonotope_iff` (`✓ std3`). ∎

*Citation.* Spencer Backman, Matthew Baker, and Chi Ho Yuen (2019). *Geometric bijections for regular matroids, zonotopes, and Ehrhart theory*. DOI: [10.1017/fms.2019.40](https://doi.org/10.1017/fms.2019.40). URL: <https://arxiv.org/abs/1701.01051v3>.

*Commentary.*

Each edge segment supplies one unit of mass within its endpoints, and its coordinates are nonnegative. For any vertex subset, the demanded integral mass is therefore at most the number of edges incident to that subset. Hall's theorem matches a slot for each unit of vertex demand to a distinct incident edge. Total mass equals the number of edges, so every edge is matched. Conversely every endpoint assignment is a choice of points on the segments.

Proposition 4.1.3 gives the corresponding description by discrete orientations modulo circuit reversals for a totally unimodular column zonotope. Choose a reference direction u to v on each edge. Its signed incidence column is e_v − e_u, and translating [0, e_v − e_u] by e_u gives [e_u, e_v]. Translation by the sum of these integral tail vectors takes their lattice points to ours. For each column, the choices 0 and e_v − e_u become the two endpoint contributions e_u and e_v. The Lean proof obtains this support directly by Hall matching.

**Theorem 1.4 (The coefficient of the normalized power).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.coeff_pow_eq_card_orderedTuples`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.coeff_pow_eq_card_orderedTuples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the sum of one monomial for each vector in a finite set of natural exponents. On expanding its k-th power, the choices are indexed by Fin k and the monomial exponent is the sum of those choices. The coefficient at a given exponent counts exactly the tuples with that sum.

**Definition 1.5 (Bounded multiplicities of a multiset).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.multisetMultiplicityEquiv`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.multisetMultiplicityEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite summand type and weights in any additive commutative monoid, a multiset of size k and prescribed total weight corresponds to one count from zero through k for each element. The counts sum to k and their weighted sum is the prescribed weight.

**Theorem 1.6 (The coefficient of the truncated geometric product).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.coeff_unordered_eq_card_multisets`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.coeff_unordered_eq_card_multisets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give each distinct vector a factor whose terms encode zero through k copies of that vector. The extra variable records the number of copies. In the product, extracting size k and the prescribed vector sum counts exactly the corresponding multisets, by the equivalence with bounded multiplicities.

**Theorem 1.7 (The two counts at a prescribed lattice point).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.result` (`✓ std3`). ∎

*Resolves.* `Problems/jiang-zhou-2026-graphical-zonotope-problem-2` (proved) by `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-zhou-2026-graphical-zonotope-problem-2","declaration_gid":"D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang and Yangbiao Zhou (2026). *h*-polynomial of graphical zonotope*. DOI: [10.48550/arXiv.2612.14165](https://doi.org/10.48550/arXiv.2612.14165). URL: <https://arxiv.org/abs/2612.14165v1>.

*Commentary.*

Let G be any finite simple graph, k a nonnegative integer, and x a lattice point in the real scalar dilate kZ_G. Let A be the support of the edge product over the natural numbers. The elements of A are exactly the lattice points of Z_G, expressed as nonnegative exponent vectors.

The ordered count is the coefficient at x in the k-th power of the sum of one monomial for each element of A. The unordered count is the coefficient of size k and exponent x in the product over A of geometric factors through degree k. The size variable has index none and the vertex variables have indices some v. Each factor allows repetitions of its lattice point, and the product chooses one multiplicity per distinct point.

The ordered domain consists of tuples indexed by Fin k. The unordered domain consists of size-k multisets. In either domain, the summands lie in Z_G and their sum is x. Problem 2 asks for positive k and the theorem also covers k = 0. The graph can be disconnected or edgeless and the vertex type can be empty.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.coeff_pow_eq_card_orderedTuples`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.coeff_unordered_eq_card_multisets`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.multisetMultiplicityEquiv`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.nat_mem_zonotope_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.result`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.support_graphPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.zonotope`
