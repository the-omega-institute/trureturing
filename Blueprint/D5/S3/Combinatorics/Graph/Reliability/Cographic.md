# Cographic algebra of a labelled multigraph

## Abstract

Deleting edge labels retains the vertex set. A simple cycle uses distinct cyclic vertices and distinct labels, admitting a loop and a cycle consisting of two parallel edges.

**Theorem 1.1 (Cycle relations).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.sum_edgeVariable_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.sum_edgeVariable_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

The sum of the quotient variables of the edges of each simple cycle vanishes.

**Theorem 1.2 (Products in the quotient grading).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.prod_edgeVariable_mem_degreePiece`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.prod_edgeVariable_mem_degreePiece` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

The product of the variables of an edge set belongs to the homogeneous piece of degree equal to the size of that set.

**Theorem 1.3 (Size of a spanning deletion).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.deletable_size_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.deletable_size_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

A deletable set has at most the number of edges minus the number of vertices plus one elements.

**Theorem 1.4 (A deletion retaining a spanning tree).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.exists_deletable_of_rank_size`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.exists_deletable_of_rank_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

For a connected finite multigraph, lift each edge of a spanning tree of the underlying simple graph to an edge label. Deleting the other labels attains the size bound.

**Theorem 1.5 (Independent columns and connectivity).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.cycleColumns_independent_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.cycleColumns_independent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

Suppose the original multigraph is connected, its edge-label set is finite, and the row indicators span its binary cycle space. The columns indexed by a set of deleted edges are independent over the field with two elements exactly when deletion preserves connectivity. A cut gives a dependence and a surviving path isolates a deleted edge in a simple cycle.

**Theorem 1.6 (Distinct supporting cycles).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.matching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.matching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

The linear representative selection theorem supplies an injection from a deletable edge set into basis cycles containing those labels.

**Theorem 1.7 (Normalized reliability polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.reliabilityR_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.reliabilityR_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

For a nonempty finite vertex set and deletable sets satisfying the size bound, the ordinary all-terminal polynomial is the product of the normalized polynomial and the survival factor with exponent one less than the vertex count.

**Theorem 1.8 (Squarefree spanning).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.degreePiece_eq_deletableSquarefreePiece`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.degreePiece_eq_deletableSquarefreePiece` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

Suppose the graph has finitely many edge labels and the rows come from a finite family of simple cycles in the graph, with independent columns for every deletable edge set. The degree-n quotient piece equals the span of squarefree monomials of deletable n-element sets. A cut monomial vanishes, and the cycle equations replace repeated variables with variables outside the support.

**Theorem 1.9 (Independent cographic columns).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Cographic.independentDeletableColumns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Cographic.independentDeletableColumns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

A binary basis of simple cycles in a connected multigraph supplies the independent-column condition for all deletable sets.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.cycleColumns_independent_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.degreePiece_eq_deletableSquarefreePiece`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.deletable_size_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.exists_deletable_of_rank_size`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.independentDeletableColumns`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.matching`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.prod_edgeVariable_mem_degreePiece`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.reliabilityR_factorization`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Cographic.sum_edgeVariable_eq_zero`
- Dependency: [D5/S3/Combinatorics/Matroids/LinearRado](../../Matroids/LinearRado.md)
