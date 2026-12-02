# Consecutive violations in tree independence polynomials

## Abstract

For every positive natural K, some finite simple tree has strict log-concavity violations at K consecutive interior indices.

In the introduction to Linear recurrences for non-log-concave independence polynomials of trees, Bautista-Ramos, Guillén-Galván and Gómez-Salgado write, ‘Our methods suggest that arbitrarily many consecutive violations are possible.’ The final paragraph of Section 4.4 gives a finite family with five consecutive violations. The determinant estimate below yields a block of any prescribed positive length K with the arm count fixed at 15·5^K and every sufficiently large copy count m. See arXiv:2603.14204v1, pp. 1 and 12, DOI 10.1007/s00373-026-03054-4.

**Definition 1.1 (Vertex labels).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For all natural l and m, the labels distinguish two hubs, two vertices in each of l arms, and seven vertices in each of m paths.

**Definition 1.2 (Edges of the construction).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph` (`✓ std3`).

*Citation.* César Bautista-Ramos, Carlos Guillén-Galván, Paulino Gómez-Salgado (2026). *Linear recurrences for non-log-concave independence polynomials of trees*. DOI: [10.1007/s00373-026-03054-4](https://doi.org/10.1007/s00373-026-03054-4). URL: <https://arxiv.org/abs/2603.14204v1>.

*Commentary.*

Join the hubs v and w. Attach each two-edge arm to w and join v to vertex 3 in each zero-indexed seven-vertex path. This is the k=2, n=1 case of the tree family in Theorem 4.11 of Bautista-Ramos, Guillén-Galván and Gómez-Salgado. Their base tree is T₁,ℓ with root v. Each scale graph Z₂(S₂,₁) is a seven-vertex path rooted at its middle. See arXiv:2603.14204v1, pp. 1–2 and 10.

**Theorem 1.3 (The labelled graph is a tree).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph_isTree` (`✓ std3`). ∎

*Citation.* César Bautista-Ramos, Carlos Guillén-Galván, Paulino Gómez-Salgado (2026). *Linear recurrences for non-log-concave independence polynomials of trees*. DOI: [10.1007/s00373-026-03054-4](https://doi.org/10.1007/s00373-026-03054-4). URL: <https://arxiv.org/abs/2603.14204v1>.

*Commentary.*

For all natural l and m, following parent edges decreases distance to v, so each vertex reaches v. The nonroot labels are in bijection with the edges. Connectivity and this edge count give the tree property.

**Theorem 1.4 (Independence number and reflected coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.reflected_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.reflected_coefficients` (`✓ std3`). ∎

*Citation.* César Bautista-Ramos, Carlos Guillén-Galván, Paulino Gómez-Salgado (2026). *Linear recurrences for non-log-concave independence polynomials of trees*. DOI: [10.1007/s00373-026-03054-4](https://doi.org/10.1007/s00373-026-03054-4). URL: <https://arxiv.org/abs/2603.14204v1>.

*Commentary.*

For all natural l and m, the graph has independence number N=l+1+4m by the specialization of Theorem 4.11(i). Part (ii) gives the reflected factorization by occupancy at v. The formal proof derives this factorization with finite independent-set sums and shows that, for every natural r at most N, coefficient r of reflectedPolynomial(l,m) counts independent sets of size N−r. The private lemmas countPolynomial_delete and coeff_countPolynomial are rational-polynomial variants of the frozen HardCore results partition_delete and coeff_independencePolynomial_eq_card_indepSetFinset. They serve the graph factorization and the coefficient bridge, respectively. The positive reflected constant term certifies a set of size N, and the degree bound excludes larger sets.

**Theorem 1.5 (Arbitrarily many consecutive violations).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations` (`✓ std3`). ∎

*Resolves.* `Problems/bautista-ramos-guillen-galvan-gomez-salgado-2026-consecutive-violations` (proved) by `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bautista-ramos-guillen-galvan-gomez-salgado-2026-consecutive-violations","declaration_gid":"D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* César Bautista-Ramos, Carlos Guillén-Galván, Paulino Gómez-Salgado (2026). *Linear recurrences for non-log-concave independence polynomials of trees*. DOI: [10.1007/s00373-026-03054-4](https://doi.org/10.1007/s00373-026-03054-4). URL: <https://arxiv.org/abs/2603.14204v1>.

*Commentary.*

For every positive natural K there exist a finite simple tree G and a natural b with 0<b and b+K−1<α(G), such that a(b+h)^2<a(b+h−1)a(b+h+1) for every h in Fin K, where a(i) counts the independent vertex sets of size i and α(G) is their largest possible size. Choose l=15·5^K and take one copy count m large enough for simultaneous determinant positivity and the index bound. Reverse the block of reflected indices to obtain the stated increasing block of original indices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.graph_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.reflected_coefficients`
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial](ConsecutiveViolationPolynomial.md)
