# Vertex-edge domination on a degree-two path

## Abstract

A local replacement on a path in an efficiently dominated simple graph gives a smaller independent vertex-edge dominating set.

**Definition 1.1 (Closed neighborhood membership).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.InClosed`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.InClosed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A vertex is in the closed neighborhood of a given vertex if it equals that vertex or is adjacent to it.

**Definition 1.2 (Efficient domination).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.EfficientDominating`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.EfficientDominating` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each closed neighborhood contains exactly one vertex of the selected finite set.

**Definition 1.3 (Vertex-edge domination).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.VEDominating`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.VEDominating` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every edge, the set contains a vertex in the closed neighborhood of at least one endpoint. This is the vertex-edge domination definition in Section 2 of Büyükçolak and Kuenzel's Girth Bounds for Well-ve-Covered Graphs (arXiv:2612.08962v1).

**Definition 1.4 (Inclusion-minimal independent domination).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.MinimalIndependentVE`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.MinimalIndependentVE` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set is independent and vertex-edge dominating. Every vertex-edge dominating subset of it equals the set itself.

**Definition 1.5 (Well-ve-covered graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.WellVECovered`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.WellVECovered` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Any two inclusion-minimal independent vertex-edge dominating finite sets have the same cardinality.

**Definition 1.6 (Path with degree-two internal vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.IsDegreeTwoPath`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.IsDegreeTwoPath` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The path is an injection from the integers 0 through 12 into the vertex type. Consecutive positions are adjacent, and each internal vertex has only its predecessor and successor as neighbors.

**Definition 1.7 (The replacement set).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.replacement`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.replacement` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Delete the vertices at positions 3, 6, and 9 from the given set and add the vertices at positions 4 and 8.

**Theorem 1.8 (The replacement is independent and covers every edge).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.replacement_independent_ve_dominating`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.replacement_independent_ve_dominating` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let D efficiently dominate a simple graph and meet the degree-two path exactly at positions 0, 3, 6, 9, and 12. The replacement is independent and vertex-edge dominating, and its cardinality is the cardinality of D minus one. Any vertex that loses its original witness is on the path. The only potentially uncovered vertices are at positions 2, 6, and 10, and no two of these are adjacent. The added vertices have only consecutive path neighbors, with none selected after the replacement. The path endpoints may have additional neighbors.

**Theorem 1.9 (The graph fails well-ve-coveredness).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.not_wellVECovered_of_degreeTwoPath`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.not_wellVECovered_of_degreeTwoPath` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same path and selection hypotheses, suppose each vertex of D is incident to an edge. Each such edge has its selected endpoint as the unique witness in D by efficient domination at both endpoints, so D is inclusion-minimal. A minimal vertex-edge dominating subset of the replacement inherits independence and is strictly smaller than D.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.EfficientDominating`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.InClosed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.IsDegreeTwoPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.MinimalIndependentVE`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.VEDominating`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.WellVECovered`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.not_wellVECovered_of_degreeTwoPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.replacement`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.replacement_independent_ve_dominating`
