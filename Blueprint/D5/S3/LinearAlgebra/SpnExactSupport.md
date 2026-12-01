# Exact matrix realization of SPN graphs

## Abstract

Relate exact matrix graph realization to the weak-support SPN graph property.

**Definition 1.1 (Exact matrix graph).**

Lean statement: `D5/S3/LinearAlgebra/SpnExactSupport.ExactSupportedOn`

*Formalization.* `D5/S3/LinearAlgebra/SpnExactSupport.ExactSupportedOn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At distinct vertices, a matrix entry is nonzero exactly when the vertices are adjacent. Both positive and negative off-diagonal entries are allowed. The diagonal is unrestricted by the graph. This is the realization convention of Hogben and Shaked-Monderer, SPN Graphs, Electronic Journal of Linear Algebra 35 (2019), 376–386, p. 376, DOI 10.13001/1081-3810.3747.

**Theorem 1.2 (Equivalence of graph support conventions).**

Lean statement: `D5/S3/LinearAlgebra/SpnExactSupport.spnGraph_iff_exactSupportedOn`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnExactSupport.spnGraph_iff_exactSupportedOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact graph realization implies weak graph support. Conversely, start with any real copositive matrix with weak graph support and add a positive multiple of the graph's symmetric zero-one adjacency matrix. Copositivity is preserved. Take the multiple smaller than the minimum of one and the magnitudes of all negative entries, so existing negative edge entries cannot be cancelled. Edges with zero entries become positive. The bound exists also for empty matrices and matrices without negative entries.

The perturbed matrices realize the graph exactly and are SPN under the exact-realization hypothesis. Their continuous limit at parameter zero is SPN by closedness. This formalizes the support-extension argument underlying Shaked-Monderer, SPN graphs: when copositive = SPN, arXiv:1604.02172v1, Lemma 4.2, PDF p. 11, Linear Algebra and its Applications 509 (2016), 82–113, DOI 10.1016/j.laa.2016.07.018. The equivalent properties impose no graph support constraint on either summand in an SPN decomposition.

## References

- Truth anchor: `D5/S3/LinearAlgebra/SpnExactSupport.ExactSupportedOn`
- Truth anchor: `D5/S3/LinearAlgebra/SpnExactSupport.spnGraph_iff_exactSupportedOn`
- Dependency: [D5/S3/LinearAlgebra/SpnReductions](SpnReductions.md)
