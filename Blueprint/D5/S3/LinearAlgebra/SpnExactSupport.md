# Exact matrix realization of SPN graphs

## Abstract

Relate exact matrix graph realization to the weak-support SPN graph property.

**Definition 1.1 (Exact matrix graph).**

Lean statement: `D5/S3/LinearAlgebra/SpnExactSupport.ExactSupportedOn`

*Formalization.* `D5/S3/LinearAlgebra/SpnExactSupport.ExactSupportedOn` (`✓ std3`).

*Citation.* Leslie Hogben; Naomi Shaked-Monderer (2019). *SPN Graphs*. DOI: [10.13001/1081-3810.3747](https://doi.org/10.13001/1081-3810.3747). URL: <https://journals.uwyo.edu/index.php/ela/article/download/1989/1989>.

*Commentary.*

At distinct vertices, a matrix entry is nonzero exactly when the vertices are adjacent. Both positive and negative off-diagonal entries are allowed. The diagonal is unrestricted by the graph. This is the realization convention on p. 376. The Lean predicate tests the pattern on any real matrix. Copositivity of a realization supplies symmetry.

**Theorem 1.2 (Equivalence of graph support conventions).**

Lean statement: `D5/S3/LinearAlgebra/SpnExactSupport.spnGraph_iff_exactSupportedOn`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnExactSupport.spnGraph_iff_exactSupportedOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Exact graph realization implies weak graph support. Conversely, start with any real copositive matrix with weak graph support and add a positive multiple of the graph's symmetric zero-one adjacency matrix. Copositivity is preserved. Take the multiple smaller than the minimum of one and the magnitudes of all negative entries, so existing negative edge entries cannot be cancelled. Edges with zero entries become positive. The bound exists also for empty matrices and matrices without negative entries.

The perturbed matrices realize the graph exactly and are SPN under the exact-realization hypothesis. Their continuous limit at parameter zero is SPN by closedness. The equivalent predicates follow from the support-extension argument of Lemma 4.2. Both predicates permit unrestricted support for each summand in an SPN decomposition.

## References

- Truth anchor: `D5/S3/LinearAlgebra/SpnExactSupport.ExactSupportedOn`
- Truth anchor: `D5/S3/LinearAlgebra/SpnExactSupport.spnGraph_iff_exactSupportedOn`
- Dependency: [D5/S3/LinearAlgebra/SpnReductions](SpnReductions.md)
