# Strict matching

## Abstract

An involutive automorphism pairs adjacent moved vertices and has a clique of fixed vertices. Edges between distinct transposed pairs are permitted.

**Definition 1.1 (Strict matching).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.StrictlyMatched`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.StrictlyMatched` (`✓ std3`).

*Citation.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An involutive automorphism pairs adjacent moved vertices and has a clique of fixed vertices. Edges between distinct transposed pairs are permitted.

**Theorem 1.2 (Complement involutions).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasStrictlyMatched_iff_hasEdgeFree_compl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasStrictlyMatched_iff_hasEdgeFree_compl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An unordered pair fixed as a set consists of two fixed vertices or the endpoints of a transposition. These are precisely the pairs required to be edges of the original graph. The same two cases give the converse.

**Theorem 1.3 (Ordinary isomorphism and supports).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.nonempty_iso_iff_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.nonempty_iso_iff_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

At the same finite vertex order, two graphs are isomorphic exactly when their induced nonisolated supports are isomorphic.

**Definition 1.4 (The quotient equivalence at fixed deficit).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.deficitClassEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.deficitClassEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Assume d is at most choose(n, 2). The original carrier has n vertices, exactly choose(n, 2) minus d edges and a strictly matched involution. The support carrier has no isolated vertices, at most min(n, 2d) vertices, exactly d edges and an involution moving every unordered edge. Both carriers are quotiented by ordinary graph isomorphism. The forward map pads a support graph to n vertices with isolates fixed by the involution and then takes the complement. The inverse takes the complement of an original graph and restricts it to the induced subgraph on its nonisolated vertices.

**Definition 1.5 (Edge free).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.EdgeFree`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.EdgeFree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An involutive automorphism moves each unordered edge.

**Definition 1.6 (Has edge free).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.HasEdgeFree`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.HasEdgeFree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The graph admits an involutive automorphism moving each unordered edge.

**Theorem 1.7 (Edge free iff endpoints).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.edgeFree_iff_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.edgeFree_iff_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Given involutivity, an edge is fixed setwise precisely when its endpoints are both fixed or exchanged.

**Definition 1.8 (Compl iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.complIso`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.complIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The same vertex bijection gives an isomorphism of complements.

**Theorem 1.9 (Strictly matched iff edge free compl).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.strictlyMatched_iff_edgeFree_compl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.strictlyMatched_iff_edgeFree_compl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An automorphism is strictly matched exactly when its complement automorphism is involutive and moves every edge.

**Theorem 1.10 (Has edge free of iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_of_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_of_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Existence of the involution is invariant under graph isomorphism by conjugation.

**Definition 1.11 (Support iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportIso`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A graph isomorphism induces an isomorphism of nonisolated supports.

**Definition 1.12 (Support sum iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportSumIso`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportSumIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A graph is isomorphic to the disjoint sum of its support and an edgeless graph on its isolated vertices.

**Theorem 1.13 (Has edge free pad).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_pad`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_pad` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The involution on an original support extends over any edgeless summand by fixing the added vertices.

**Theorem 1.14 (Has edge free support iff).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_support_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_support_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Existence of an edge-moving involution is equivalent on the graph and its induced support.

**Theorem 1.15 (Support induce support eq univ).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.support_induce_support_eq_univ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.support_induce_support_eq_univ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Every vertex of the induced support belongs to its support.

**Theorem 1.16 (Card le twice edges of support eq univ).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_le_twice_edges_of_support_eq_univ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_le_twice_edges_of_support_eq_univ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The degree sum bounds the order of a finite graph with full support by twice its edge cardinality.

**Theorem 1.17 (Card edge set induce support).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_edgeSet_induce_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_edgeSet_induce_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The induced support has the same edge cardinality as the original graph.

**Theorem 1.18 (Card edge set add compl).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_edgeSet_add_compl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_edgeSet_add_compl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The edge cardinalities of a graph and its complement sum to the number of unordered distinct vertex pairs.

**Definition 1.19 (Original graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.OriginalGraphs`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.OriginalGraphs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Labeled graphs on Fin n with exactly m edges admitting a strictly matched involution.

**Definition 1.20 (Support graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.SupportGraphs`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.SupportGraphs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Labeled full-support graphs of order at most b with d edges admitting an edge-moving involution.

**Definition 1.21 (Original iso setoid).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.originalIsoSetoid`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.originalIsoSetoid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The relation compares the original graph via ordinary graph isomorphism.

**Definition 1.22 (Support iso setoid).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportIsoSetoid`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportIsoSetoid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The relation compares the support graph via ordinary graph isomorphism.

**Definition 1.23 (Original classes).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.OriginalClasses`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.OriginalClasses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The quotient of the labeled original graphs by graph isomorphism.

**Definition 1.24 (Support classes).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.SupportClasses`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.SupportClasses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The quotient of the labeled supports by graph isomorphism.

**Definition 1.25 (Original count).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.originalCount`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.originalCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The cardinality of the quotient of eligible original graphs.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.EdgeFree`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.HasEdgeFree`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.OriginalClasses`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.OriginalGraphs`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.StrictlyMatched`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.SupportClasses`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.SupportGraphs`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_edgeSet_add_compl`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_edgeSet_induce_support`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.card_le_twice_edges_of_support_eq_univ`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.complIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.deficitClassEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.edgeFree_iff_endpoints`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_of_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_pad`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasEdgeFree_support_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.hasStrictlyMatched_iff_hasEdgeFree_compl`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.nonempty_iso_iff_support`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.originalCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.originalIsoSetoid`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.strictlyMatched_iff_edgeFree_compl`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportIsoSetoid`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.supportSumIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/MatchedInvolutions.support_induce_support_eq_univ`
