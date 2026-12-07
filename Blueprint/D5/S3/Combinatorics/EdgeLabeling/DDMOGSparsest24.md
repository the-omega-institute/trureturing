# Minimum arc count of a connected DDMOG at order 24

## Abstract

The minimum arc count of a connected DDMOG on twenty-four vertices is 36.

**Theorem 1.1 (A DDM labeling has weight zero at every vertex).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall D \in \operatorname{Digraph}\left(V\right),\; \forall f \in V \to Int,\; \operatorname{IsDDMLabeling}\left(D, f\right) \Rightarrow \left(\forall v \in V,\; \operatorname{weight}\left(D, f, v\right) = 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.weight_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Let D be a digraph on a finite vertex type V and let f be a DDM labeling by the integers 1 through the cardinality of V. For a vertex v, weight(D,f,v) is the incoming label sum minus the outgoing label sum. The choice of v supplies a vertex of V. Each arc contributes its endpoint label product with opposite signs to the sum of labeled weights. That sum is zero. Since the label sum is positive and the weight is common to all vertices, the weight at v is zero.

**Theorem 1.2 (Underlying adjacency comes from an arc in either direction).**

$$\forall V \in Type,\; \forall D \in \operatorname{Digraph}\left(V\right),\; \operatorname{Asymm}\left(\operatorname{Adj}\left(D\right)\right) \Rightarrow \left(\forall u \in V,\; \forall v \in V,\; (\operatorname{Adj}\left(\operatorname{U}\left(D\right), u, v\right) \Leftrightarrow \left(\operatorname{Adj}\left(D, u, v\right) \lor \operatorname{Adj}\left(D, v, u\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.underlying_adj_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Let D be a digraph on a vertex type V and assume its arc relation is asymmetric. The simple graph U(D) is Digraph.toSimpleGraphInclusive. For any vertices u and v, an arc in either direction implies that the vertices are distinct by asymmetry. This supplies the distinctness condition for adjacency in U(D).

**Theorem 1.3 (A balanced vertex of positive degree has at least three neighbors).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall D \in \operatorname{Digraph}\left(V\right),\; \forall f \in V \to Int,\; \operatorname{Asymm}\left(\operatorname{Adj}\left(D\right)\right) \Rightarrow \left((\forall u \in V,\; 0 < f\left(u\right)) \Rightarrow \left(\operatorname{Injective}\left(f\right) \Rightarrow \left(\forall v \in V,\; 0 < \operatorname{degree}\left(\operatorname{U}\left(D\right), v\right) \Rightarrow \left(\operatorname{weight}\left(D, f, v\right) = 0 \Rightarrow 3 \le \operatorname{degree}\left(\operatorname{U}\left(D\right), v\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_le_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Let D be an asymmetric digraph on a finite vertex type V with positive injective integer labels f. At a vertex v of positive underlying degree and weight zero, the incoming and outgoing label sums agree. Both neighbor sets are nonempty and they are disjoint by asymmetry. With one neighbor in each set, equality of sums would give equal labels to distinct vertices. This is the pointwise degree bound used at order 11.

**Theorem 1.4 (An asymmetric digraph has one arc per underlying edge).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall D \in \operatorname{Digraph}\left(V\right),\; \operatorname{Asymm}\left(\operatorname{Adj}\left(D\right)\right) \Rightarrow \operatorname{edgeCount}\left(D\right) = \operatorname{card}\left(\operatorname{edgeFinset}\left(\operatorname{U}\left(D\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.edgeCount_eq_card_edgeFinset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

For an asymmetric digraph D on a finite vertex type V, send the arc (u,v) to the unordered edge with endpoints u and v in U(D). Asymmetry excludes opposite arcs, giving injectivity. Each underlying edge comes from an arc in one direction, giving surjectivity. Order 11 uses this count equality in the handshaking identity.

**Theorem 1.5 (The degree-sum bound and its cubic equality case).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall D \in \operatorname{Digraph}\left(V\right),\; \forall f \in V \to Int,\; \operatorname{Asymm}\left(\operatorname{Adj}\left(D\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(D, f\right) \Rightarrow \left((\forall x \in V,\; 0 < \operatorname{degree}\left(\operatorname{U}\left(D\right), x\right)) \Rightarrow \left(3 \times \operatorname{card}\left(V\right) \le 2 \times \operatorname{edgeCount}\left(D\right) \land (3 \times \operatorname{card}\left(V\right) = 2 \times \operatorname{edgeCount}\left(D\right) \Leftrightarrow \operatorname{IsRegularOfDegree}\left(\operatorname{U}\left(D\right), 3\right))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Let U(D) be Digraph.toSimpleGraphInclusive. The vertex type V has a Fintype instance. The predicate Asymm applies to the arc relation Adj(D), so it excludes loops and opposite arcs. Each arc then corresponds to one undirected edge of U(D). The labels are integers. IsDDMLabeling requires a bijection onto the integers from 1 through the cardinality of V, and a common vertex weight, computed as incoming minus outgoing label sum. Positive degree is the paper's no-isolated-vertices assumption.

Multiplying each vertex weight by its label and summing gives zero because each arc contributes its endpoint product once with each sign. At each vertex, the carrier is nonempty and the sum of labels is positive, so the common weight is zero. A positive-degree vertex must have both an in-neighbor and an out-neighbor. If it has degree two, balance gives equal labels to these distinct vertices, contrary to injectivity. Handshaking now gives the inequality. Equality holds precisely when every degree is three, because all degrees are at least three. Summing the degrees of a cubic underlying graph also gives the converse.

The argument formalizes the degree-sum part of Lemma 3.1, using Definitions 1.1–1.2 and the degree restriction in Lemma 1.3. The equality criterion records the exact equality condition for that part of the bound.

Mathematical checks of the hypotheses. Without positive degree, the edgeless singleton is asymmetric and label 1 gives a DDM labeling with weight 0. The bound fails because n = 1 and m = 0 give 3 > 0.

Without the DDM-labeling hypothesis, take the single arc from the vertex labeled 1 to the vertex labeled 2. The relation is asymmetric and both underlying degrees are 1. The weights are −2 and 1, respectively, and n = 2 and m = 1 give 6 > 2.

Without Asymm, put both opposite arcs between the vertices labeled 1 and 2. Both underlying degrees are 1. Each vertex has the same in-neighbor and out-neighbor, so both weights are 0 and the labels give a DDM labeling. The two arcs give n = 2 and m = 2, hence 6 > 4.

**Theorem 1.6 (The connected minimum at order 24 is 36).**

$$\operatorname{IsLeast}\left(\{m : Nat | \exists D \in \operatorname{Digraph}\left(\operatorname{Fin}\left(24\right)\right),\; \exists f \in \operatorname{Fin}\left(24\right) \to Int,\; \operatorname{Asymm}\left(\operatorname{Adj}\left(D\right)\right) \land \left(\operatorname{Connected}\left(\operatorname{U}\left(D\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(D, f\right) \land \operatorname{edgeCount}\left(D\right) = m\right)\right)\}, 36\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.connectedArcCounts24_isLeast` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-ddmog-order-24` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.connectedArcCounts24_isLeast`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-ddmog-order-24","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.connectedArcCounts24_isLeast","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Question 1.15 asks how many arcs a connected minimal sparsity DDMOG has at a given order and at which orders this count differs from MS(n). Definition 1.13 defines MS(n) as the minimum among DDMOGs with no isolated vertices. Theorem 1.14 and Table 2 give MS(24) = 36. The statement here resolves both clauses at order 24. Fin(24) indexes all 24 vertices up to relabeling. Connected means that the undirected graph U(D) is connected.

Every connected underlying graph on these 24 vertices has positive degree at every vertex. The general degree-sum bound gives 72 at most twice the arc count. To attain 36, label the vertex indexed by i with i + 1 for i from 0 through 23. Use these arcs in index coordinates.

(0,9), (7,0), (7,5), (5,19), (6,7), (6,14), (11,5), (11,14), (14,18), (18,23), (8,2), (8,18), (20,4), (20,11), (4,2), (4,17), (2,13), (16,1), (16,20), (1,0), (1,15), (17,15), (15,19), (19,21), (13,12), (9,13), (10,3), (10,17), (3,23), (12,3), (12,9), (21,8), (21,10), (22,6), (22,16), (23,22).

The oriented pairs are distinct and have no loops or opposites. The incoming and outgoing label sums agree vertex by vertex. Their common values in index order are 10, 17, 14, 24, 21, 20, 23, 7, 22, 14, 22, 21, 14, 13, 19, 20, 23, 16, 24, 22, 17, 20, 24, 23. For connectivity, take root 0. The following underlying edges each join an already reached vertex to a new vertex.

(0,9), (0,7), (0,1), (9,13), (9,12), (7,5), (7,6), (1,16), (1,15), (13,2), (12,3), (5,19), (5,11), (6,14), (6,22), (16,20), (15,17), (2,8), (2,4), (3,10), (3,23), (19,21), (14,18). These 23 edges reach every vertex. The certificate proves membership of 36 in the set of feasible counts. The lower bound proves leastness.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.connectedArcCounts24_isLeast`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.edgeCount_eq_card_edgeFinset`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_le_degree`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.underlying_adj_iff`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24.weight_eq_zero`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/AceskaLortRippergerSparsest14](AceskaLortRippergerSparsest14.md)
