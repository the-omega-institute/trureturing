# Copositivity, vertex splitting and negative-row elimination

## Abstract

Matrix reductions for the classification of finite simple SPN graphs.

All index types are finite, and all matrix entries are real. COP means symmetric and nonnegative quadratic form on every nonnegative vector. SPN means a sum of a positive semidefinite matrix and a symmetric entrywise nonnegative matrix.

**Definition 1.1 (Weak graph support).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.SupportedOn`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.SupportedOn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matrix entry at distinct nonadjacent vertices is zero. Graph edges may have zero entries. The diagonal is unrestricted by graph support.

**Definition 1.2 (SPN graph).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.SPNGraph`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.SPNGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Every copositive matrix weakly supported on the graph has an SPN decomposition. The summands have no individual graph support constraint. The original graph convention in the 2016 introduction uses exact support.

**Theorem 1.3 (Copositive congruence).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.cop_congr_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.cop_congr_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite rectangular real entrywise nonnegative matrix L and copositive A, the matrix LᵀAL is copositive. The quadratic form tests A on Lx, which is nonnegative for every nonnegative x.

**Theorem 1.4 (SPN congruence).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.spn_congr_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.spn_congr_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any such L and SPN A, the matrix LᵀAL is SPN. The PSD term remains PSD by congruence and every entry of the other term is a sum of nonnegative products.

**Definition 1.5 (Bordering by one coordinate).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.borderMatrix`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.borderMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On Option I, the distinguished diagonal is α, the distinguished incident row and column are b, and the residual principal block is Q.

**Definition 1.6 (Diagonal regularization).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.regularize`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.regularize` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Regularize A by adding ε times the identity of the same matrix dimension.

**Theorem 1.7 (Regularized off-diagonal entries).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.regularize_apply_offdiag`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.regularize_apply_offdiag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct indices i,j, the entry remains Aᵢⱼ.

**Theorem 1.8 (Removal of strictification).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.spn_of_regularize`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.spn_of_regularize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If A+εI is SPN for every real ε>0, then A is SPN. The inverse image of the closed SPN cone under this continuous affine matrix map is closed and contains every positive ε, hence contains zero.

**Definition 1.9 (Two-coordinate identification).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.splitCollapse`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.splitCollapse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On Option (Option I), the outer none and some none both map to none. Each some (some i) maps to some i.

**Definition 1.10 (Duplication matrix).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.splitDuplication`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.splitDuplication` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entry at old coordinate i and new coordinate j is one if the collapse of i equals j, and zero otherwise.

**Definition 1.11 (Split matrix).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.splitMatrix`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.splitMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a symmetric matrix with distinguished diagonal α and residual block C, specify vectors b,c and real t. On the two distinguished coordinates followed by the residual block, the diagonal entries are α+t,t, the mutual entry is −t, the incident rows are b and c, and the residual block is C.

**Theorem 1.12 (Quadratic identity).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.splitMatrix_quad`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.splitMatrix_quad` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For symmetric A and incident weights b+c equal to the original incident row, the split quadratic form at arbitrary real x,z,y equals the original form at x,y plus t(z−x)²+2(z−x)cᵀy. Here x,z are the two distinguished coordinates and y is the residual vector.

**Theorem 1.13 (Copositive split lift).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.cop_splitMatrix_regularize`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.cop_splitMatrix_regularize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a real symmetric copositive matrix and let the incident vectors satisfy bᵢ+cᵢ=A(some i, none) for every residual index i. For every ε>0 and t>(∑ᵢ cᵢ²)/ε, the split of A+εI is copositive. Completing the square and applying finite Cauchy–Schwarz gives the lower bound εx²+(ε−(∑ᵢ cᵢ²)/t)·(∑ᵢ yᵢ²) on the split quadratic form for every nonnegative x,z,y. The residual block may be empty or singular, and the incident weights may have either sign or be zero.

**Theorem 1.14 (Exact compression).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.splitMatrix_compress`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.splitMatrix_compress` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For symmetric A and b+c equal to the original incident weights, duplication congruence of the split matrix equals A for every real t. The mutual penalty cancels when the two coordinates are identified.

**Theorem 1.15 (Return to the original matrix).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.spn_of_split_regularize`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.spn_of_split_regularize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given copositive A and incident splitting b+c, if the split of A+εI with t=1+(sum of cᵢ²)/ε is SPN for every ε>0, compression gives SPN for A+εI at each ε. Closedness gives SPN for A.

**Theorem 1.16 (Edge deletion).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.mono`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.mono` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

For two graphs on the same finite vertex type with H a subgraph in the adjacency order of G, SPN of G implies SPN of H. This is the spanning-subgraph case of Lemma 4.2, formulated with weak support.

**Theorem 1.17 (Relabeling).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.comap_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.comap_equiv` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

The inverse image graph under a vertex equivalence is SPN whenever the original graph is SPN. The proof uses the permutation invariance of both cones in §2.2, with reindexing between arbitrary equivalent finite types.

**Theorem 1.18 (Contraction in split coordinates).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.map_splitCollapse`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.map_splitCollapse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If an SPN graph on Option (Option I) contains the distinguished edge, its image under splitCollapse is SPN. Allocate each contracted incident weight to the first endpoint when that adjacency exists and otherwise to the second. A nonedge at both endpoints forces the original weight zero. The unchanged residual adjacency and the distinguished edge certify support for every regularized split lift.

**Definition 1.19 (Indexing an edge and its complement).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.edgeSplitEquiv`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.edgeSplitEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For distinct vertices u,v, the outer none labels u, some none labels v, and some (some i) labels a vertex distinct from both. This relabeling is a bijection.

**Definition 1.20 (Edge quotient).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.edgeCollapse`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.edgeCollapse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compose the inverse of edgeSplitEquiv with splitCollapse to identify precisely u and v. The native SimpleGraph.map takes the image of the adjacency relation restricted to distinct vertices.

**Theorem 1.21 (Contraction of an arbitrary edge).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.edge_contraction`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.edge_contraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Leslie Hogben; Naomi Shaked-Monderer (2019). *SPN Graphs*. DOI: [10.13001/1081-3810.3747](https://doi.org/10.13001/1081-3810.3747). URL: <https://journals.uwyo.edu/index.php/ela/article/download/1989/1989>.

*Commentary.*

For every finite simple SPN graph G and every adjacent pair u,v, the graph obtained by the edge quotient is SPN. The native graph map removes the collapsed loop and merges duplicate adjacency witnesses. This is the single-edge contraction step in Conjecture 5.4 on p. 385. The subdivision question is Conjecture 5.3 on the same page.

**Definition 1.22 (Schur complement of a scalar pivot).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.scalarSchur`

*Formalization.* `D5/S3/LinearAlgebra/SpnReductions.scalarSchur` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

For residual matrix Q, incident vector e and scalar α, each entry of the complement is Qᵢⱼ−eᵢeⱼ/α. Section 2.2 gives the Schur complement for an invertible pivot. The Lean definition uses total division, and the elimination and restoration theorems assume a positive pivot.

**Theorem 1.23 (Negative-row elimination).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.scalarSchur_cop`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.scalarSchur_cop` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Assume the bordered matrix is copositive, α>0 and every incident entry eᵢ≤0. For any nonnegative residual vector y, the minimizing distinguished coordinate −eᵀy/α is nonnegative. Testing the original matrix at this vector establishes copositivity of the Schur complement. This is the forward copositivity direction of Lemma 3.3(b). The Lean residual index type may be empty.

**Theorem 1.24 (Restoration from the complement).**

Lean statement: `D5/S3/LinearAlgebra/SpnReductions.spn_borderMatrix_of_scalarSchur`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SpnReductions.spn_borderMatrix_of_scalarSchur` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

For α>0, if the Schur complement is SPN then the bordered matrix is SPN. Extend the complement by a zero distinguished row and column, then add the PSD rank-one matrix (α,e)(α,e)ᵀ/α. This uses the decomposition in the proof of Lemma 3.4(b) and permits every sign of e.

## References

- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.SPNGraph`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.SupportedOn`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.borderMatrix`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.comap_equiv`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.cop_congr_nonneg`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.cop_splitMatrix_regularize`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.edgeCollapse`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.edgeSplitEquiv`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.edge_contraction`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.map_splitCollapse`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.mono`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.regularize`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.regularize_apply_offdiag`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.scalarSchur`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.scalarSchur_cop`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.splitCollapse`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.splitDuplication`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.splitMatrix`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.splitMatrix_compress`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.splitMatrix_quad`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.spn_borderMatrix_of_scalarSchur`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.spn_congr_nonneg`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.spn_of_regularize`
- Truth anchor: `D5/S3/LinearAlgebra/SpnReductions.spn_of_split_regularize`
- Dependency: [D5/S3/LinearAlgebra/Copositive](Copositive.md)
