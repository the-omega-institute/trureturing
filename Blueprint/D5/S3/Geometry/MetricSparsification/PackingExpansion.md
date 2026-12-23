# Finite metric packing replacement and complement expansion

## Abstract

Finite metric packing replacement and complement expansion

This is the finite counting replacement step in Guo–Li–Zhang–Zhu, Nuclear dimension of uniform Roe algebras, arXiv:2611.18311v1, Lemma 2.4. The source assumes Property A in a countable discrete space of bounded geometry and obtains uniform sparsification through Definition 2.3. Here that finite counting hypothesis is supplied directly, with the same metric space and the same parameters for every finite subset. The resulting conditional theorem includes zero radii and zero multiplicity. In the formula, X is an arbitrary type with its given MetricSpace structure, cov is covered, N is neighborhood, and Max is IsMaximizer; cardinalities and k use natural arithmetic, with k cast to the reals in the radius. This is a formalization of an existing argument, with no originality claim.

**Definition 1.1 (Covered points).**

Lean statement: `D5/S3/Geometry/MetricSparsification/PackingExpansion.covered`

*Formalization.* `D5/S3/Geometry/MetricSparsification/PackingExpansion.covered` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The covered set is the finite union of the actual finite blocks, represented by biUnion. Empty families cover the empty set.

**Definition 1.2 (Finite metric block packing).**

Lean statement: `D5/S3/Geometry/MetricSparsification/PackingExpansion.Packing`

*Formalization.* `D5/S3/Geometry/MetricSparsification/PackingExpansion.Packing` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each block is nonempty and contained in Y. Every within-block point pair has distance at most S. Every point pair from two distinct blocks has distance strictly greater than R. The empty family is permitted. The definition contains no expansion conclusion.

**Definition 1.3 (Witnessed finite closed neighborhood).**

Lean statement: `D5/S3/Geometry/MetricSparsification/PackingExpansion.neighborhood`

*Formalization.* `D5/S3/Geometry/MetricSparsification/PackingExpansion.neighborhood` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Filter Y by the existence of an actual f in F at distance at most D. This keeps empty F explicit and uses no distance to an empty set.

**Definition 1.4 (Maximum covered cardinality).**

Lean statement: `D5/S3/Geometry/MetricSparsification/PackingExpansion.IsMaximizer`

*Formalization.* `D5/S3/Geometry/MetricSparsification/PackingExpansion.IsMaximizer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A maximizer is an admissible packing whose covered cardinality is at least that of every admissible packing in the same Y with the same R and S.

**Theorem 1.5 (Finite attainment).**

Lean statement: `D5/S3/Geometry/MetricSparsification/PackingExpansion.exists_maximizer`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/MetricSparsification/PackingExpansion.exists_maximizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply Finset.exists_max_image to the admissible subfamilies of the powerset of Y. The empty family supplies a candidate. The simultaneous existence theorem chooses this maximum.

**Theorem 1.6 (Every maximum has simultaneous complement expansion).**

$$\forall R \in Real,\; \forall S \in Real,\; \forall k \in Nat,\; ((0 \le R) \land (0 \le S)) \implies ((\forall Z \in \operatorname{Finset}\left(X\right),\; \exists V \in \operatorname{Finset}\left(\operatorname{Finset}\left(X\right)\right),\; (\operatorname{Packing}\left(R, S, Z, V\right)) \land (4 \cdot k \cdot \operatorname{card}\left(Z\right) \le 4 \cdot k \cdot \operatorname{card}\left(\operatorname{cov}\left(V\right)\right) + \operatorname{card}\left(Z\right))) \implies (\forall Y \in \operatorname{Finset}\left(X\right),\; \forall U \in \operatorname{Finset}\left(\operatorname{Finset}\left(X\right)\right),\; (\operatorname{Max}\left(R, S, Y, U\right)) \implies (\forall F \in \operatorname{Finset}\left(X\right),\; (\operatorname{Subset}\left(F, \operatorname{sdiff}\left(Y, \operatorname{cov}\left(U\right)\right)\right)) \implies (k \cdot \operatorname{card}\left(F\right) \le \operatorname{card}\left(\operatorname{N}\left(Y, 4 \cdot k \cdot (R + S), F\right)\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/MetricSparsification/PackingExpansion.every_maximizer_expands` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liang Guo, Kang Li, Jiawen Zhang, Jingming Zhu (2026). *Nuclear dimension of uniform Roe algebras, arXiv:2611.18311v1*. URL: <https://arxiv.org/html/2611.18311v1>.

*Commentary.*

Fix nonnegative real R and S and a natural k, including zero. For every finite Z, assume a packing V in Z satisfies (4k)|Z| ≤ (4k)|cov(V)| + |Z|, with the same R,S,k throughout. For every finite Y, every coverage maximum U and every F contained in Y minus cov(U), the closed witnessed neighborhood at D = 4k(R+S) contains at least k|F| points.

For a hypothetical deficit and positive k, set T(j) = N(Y,j(R+S),F). Nested-shell cardinal equalities give j < 4k with 4|T(j+1) minus T(j)| < |F|. Sparsify T(j). Retain exactly those old blocks whose every point has distance greater than R from every inserted covered point; delete the other old blocks and form the actual union of inserted and retained blocks.

For a deleted block, actual witnesses a and v satisfy dist(a,v) ≤ R. Its diameter bound and an actual f in F witnessing the neighborhood membership of v give dist(z,f) ≤ S+R+j(R+S) for each deleted point z, by two applications of the distance triangle inequality. Thus deleted coverage lies in T(j+1) minus F. Additive cardinal bounds imply inserted coverage is strictly larger than deleted coverage. Inserted and retained coverage are disjoint because R ≥ 0. The new packing therefore has strictly larger covered cardinality, contradicting maximality.

The argument keeps k=0, R=0, S=0, empty carriers, empty Y and empty families. It requires no countability, bounded geometry, completeness, coloring, Property A or measure packaging. Uniformity in Z is essential to apply sparsification to the selected inner neighborhood.

**Theorem 1.7 (Existence with simultaneous expansion).**

Lean statement: `D5/S3/Geometry/MetricSparsification/PackingExpansion.exists_expanding_maximizer`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/MetricSparsification/PackingExpansion.exists_expanding_maximizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a finite coverage maximum and apply the every-maximum theorem to all uncovered F. Lemma 2.5 in the source consumes this expansion through finite Hall matching after constructing a partition boundary contained in the uncovered set. Infinite matching, Property A/MSP equivalence, colored rerouting and nuclear dimension are outside this result.

## References

- Truth anchor: `D5/S3/Geometry/MetricSparsification/PackingExpansion.IsMaximizer`
- Truth anchor: `D5/S3/Geometry/MetricSparsification/PackingExpansion.Packing`
- Truth anchor: `D5/S3/Geometry/MetricSparsification/PackingExpansion.covered`
- Truth anchor: `D5/S3/Geometry/MetricSparsification/PackingExpansion.every_maximizer_expands`
- Truth anchor: `D5/S3/Geometry/MetricSparsification/PackingExpansion.exists_expanding_maximizer`
- Truth anchor: `D5/S3/Geometry/MetricSparsification/PackingExpansion.exists_maximizer`
- Truth anchor: `D5/S3/Geometry/MetricSparsification/PackingExpansion.neighborhood`
