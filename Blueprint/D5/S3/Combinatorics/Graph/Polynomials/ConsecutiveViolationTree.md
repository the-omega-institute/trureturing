# Consecutive violations in tree independence polynomials

## Abstract

For every positive natural K, some finite simple tree has strict log-concavity violations at K consecutive interior indices.

Bautista-Ramos, Guillén-Galván and Gómez-Salgado raise this question in the introduction to Linear recurrences for non-log-concave independence polynomials of trees, arXiv:2603.14204v1, DOI 10.1007/s00373-026-03054-4. Section 4.4 gives their consecutive examples.

**Definition 1.1 (Vertex labels).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For all natural l and m, the labels distinguish two hubs, two vertices in each of l arms, and seven vertices in each of m paths.

**Definition 1.2 (Edges of the construction).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Join the hubs v and w. Attach each two-edge arm to w and join v to vertex 3 in each zero-indexed seven-vertex path.

**Theorem 1.3 (The labelled graph is a tree).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all natural l and m, following parent edges decreases distance to v, so each vertex reaches v. The nonroot labels are in bijection with the edges. Connectivity and this edge count give the tree property.

**Theorem 1.4 (Independence number and reflected coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.reflected_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.reflected_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all natural l and m, the graph has independence number N=l+1+4m. For every natural r at most N, the coefficient at r of reflectedPolynomial(l,m) equals the number of independent vertex sets of size N−r. The calculation splits the finite sum by occupancy at v and w, factors it over the remaining components, and uses the independent-set counts of the seven-vertex path and of its middle-vertex deletion. Reflection at N gives the candidate polynomial. Its strictly positive constant term certifies the existence of a set of size N, and the degree bound excludes larger sets.

**Theorem 1.5 (Arbitrarily many consecutive violations).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive natural K there exist a finite simple tree G and a natural b with 0<b and b+K−1<α(G), such that a(b+h)^2<a(b+h−1)a(b+h+1) for every h in Fin K, where a(i) counts the independent vertex sets of size i and α(G) is their largest possible size. Choose l=15·5^K and take one copy count m large enough for simultaneous determinant positivity and the index bound. Reverse the block of reflected indices to obtain the stated increasing block of original indices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.reflected_coefficients`
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial](ConsecutiveViolationPolynomial.md)
