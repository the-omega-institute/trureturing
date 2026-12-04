# Long dependency cycles with minimum bilinear SOS length

## Abstract

Long dependency cycles with minimum bilinear SOS length

**Definition 1.1 (Cells).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.Cell`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.Cell` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A cell is a pair of zero-based row and column indices.

**Definition 1.2 (Two-edge representatives).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.TwoEdge`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.TwoEdge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A two-edge is represented by a pair of cells. Simplicity rules out equal halves and overlapping representatives.

**Definition 1.3 (Configurations).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.Configuration`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.Configuration` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A configuration on m rows and n columns consists of finite sets of one-edge cells and two-edge representatives.

**Definition 1.4 (Halves).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.halves`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.halves` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

The halves of a two-edge are the two cells in its representative.

**Definition 1.5 (Opposite cells of a two-edge).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.opposite`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.opposite` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

The opposite cells exchange the column indices of the two halves.

**Definition 1.6 (Nondegeneracy).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.nondegenerate`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.nondegenerate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A two-edge is nondegenerate when its row indices differ and its column indices differ.

**Definition 1.7 (Occupation).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.occupied`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.occupied` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A cell is occupied when it is a one-edge or a half of a selected two-edge.

**Definition 1.8 (Simplicity).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.simplicity`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.simplicity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

Every two-edge has distinct halves disjoint from the one-edges. Distinct two-edges have disjoint halves.

**Definition 1.9 (Avoidance of W1).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.W1`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.W1` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

No rectangle of two distinct rows and two distinct columns has all four cells in the one-edge set.

**Definition 1.10 (Complementary pairs).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.complementary`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.complementary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

Two nondegenerate two-edges are complementary when the halves of the second are the opposite cells of the first.

**Definition 1.11 (Dependency arcs).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.dependency`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.dependency` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

An arc joins distinct selected nondegenerate two-edges when both opposite cells of the source are occupied and one is a half of the target.

**Definition 1.12 (Cyclic successor).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.next`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.next` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

The successor of a finite index increases its value by one modulo the number of indices.

**Definition 1.13 (Directed cycles).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.hasDependencyCycle`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.hasDependencyCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A cycle of length k requires k at least two and an injection from Fin k to two-edges with a dependency arc from each index to its cyclic successor.

**Definition 1.14 (Contraction blocks).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.contractionBlock`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.contractionBlock` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A block is a singleton selected nondegenerate edge with no selected complement, or a pair of selected complementary edges.

**Definition 1.15 (Arcs between blocks).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.contractedDependency`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.contractedDependency` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

An arc joins distinct contraction blocks when a dependency arc joins a member of the first to a member of the second.

**Definition 1.16 (Avoidance of W2).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.W2`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.W2` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

There is no cycle of length at least two through distinct contraction blocks linked by the contracted dependency relation.

**Definition 1.17 (Avoidance of W2′).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.W2prime`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.W2prime` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

Every selected nondegenerate two-edge has an opposite cell outside the one-edge set.

**Definition 1.18 (Vertex disjointness).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.vertexDisjoint`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.vertexDisjoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

The row projections are disjoint and the column projections are disjoint.

**Definition 1.19 (Cross-cells).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.oppositeBetween`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.oppositeBetween` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

Cross-cells pair rows of either edge with columns of the other.

**Definition 1.20 (Avoidance of W3).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.W3`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.W3` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

Every vertex-disjoint mixed pair or pair of distinct two-edges has at least one unoccupied cross-cell.

**Definition 1.21 (Displayed length).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.displayedLength`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.displayedLength` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

The displayed length is the number of one-edges plus the number of two-edges.

**Definition 1.22 (The displayed form).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.form`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.form` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

The form sums the square of the coordinate product on each one-edge and the square of the sum of the two coordinate products on each two-edge.

**Definition 1.23 (Bilinear SOS representations).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.hasSOS`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.hasSOS` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A representation of length r uses r real bilinear maps, with equality to the sum of their squares at every pair of input vectors.

**Definition 1.24 (Minimum displayed SOS length).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.irreducible`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.irreducible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

The form admits a representation of displayed length and every real bilinear SOS representation has length at least the displayed length.

**Definition 1.25 (The cyclic configuration).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.cyclic`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.cyclic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

With k+1 rows and two columns, the one-edge lies in the last row of the first column. Each of the first k rows gives a two-edge from that row in the first column to its cyclic successor in the second column.

**Definition 1.26 (Limited configurations).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.limited`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.limited` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

The one-edge set is C4-free and its cardinality is at least that of every C4-free one-edge set on the same row and column types.

**Definition 1.27 (Qi–Cui–Xu’s question).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.claim`

*Formalization.* `D5/S3/QuadraticForms/QiCuiXuLongCycles.claim` (`✓ std3`).

*Citation.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

Section 9, Open Problem 2 asks, “Could longer cycles also be allowed while preserving irreducibility?” Here irreducibility means that the minimum number of squares of real bilinear forms equals the number of displayed one-edges and two-edges.

The Lean statement strengthens the existence question by asking for every natural k at least three for a configuration with m rows and n columns, where m is at least n and n is at least two. The one-edge set is nonempty. Simplicity holds and W1, W2′ and W3 are avoided. There are no complementary two-edges, and k distinct nondegenerate two-edges form a directed cycle. The associated form is irreducible.

An arc requires both opposite cells of its source to be occupied and at least one to be a half of the target. W3 uses the journal’s cross-cells between the row vertices of either edge and the column vertices of the other.

**Theorem 1.28 (An irreducible witness for every cycle length).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.result`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QiCuiXuLongCycles.result` (`✓ std3`). ∎

*Resolves.* `Problems/qi-cui-xu-2026-open-problem-2` (proved) by `D5/S3/QuadraticForms/QiCuiXuLongCycles.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"qi-cui-xu-2026-open-problem-2","declaration_gid":"D5/S3/QuadraticForms/QiCuiXuLongCycles.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

For k at least three, use k+1 rows and two columns. Put a single one-edge in the last row of the first column, and join the first-column cell of each of the first k rows to the second-column cell of the next row, with wraparound. The halves are disjoint and avoid the one-edge. The one-edge set is C4-free, and each pair involving a two-edge shares a column. Both opposite cells of each two-edge lie in the first k rows.

The predecessor and successor supply the two occupied opposite cells. They are distinct for k at least three, so no complementary pair occurs. Following successors gives the directed cycle.

Specialization at y=(1,0) gives the sum of the k+1 row-coordinate squares. In any r-square real bilinear representation, the specialized summands define a linear map from the k+1 row coordinates into r coordinates. Its kernel is zero because the sum of real coordinate squares vanishes only at zero. Thus r is at least k+1, and the displayed decomposition attains k+1.

**Theorem 1.29 (The cycle after complementary-pair contraction).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.cyclic_violates_W2`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QiCuiXuLongCycles.cyclic_violates_W2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

For k at least three, every two-edge lies in a singleton contraction block and the successors give a directed cycle through k distinct blocks. There are no eligible blocks for k equal to zero or one. At k equal to two the complementary edges form one block. Thus W2 fails exactly when k is at least three.

**Theorem 1.30 (Row occupancy at the C4-free maximum).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.limited_row_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QiCuiXuLongCycles.limited_row_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

A maximum C4-free one-edge set in two columns meets every row. Adding a cell to an empty row preserves C4-freeness and would increase the edge count.

**Theorem 1.31 (The limited condition in two columns).**

Lean statement: `D5/S3/QuadraticForms/QiCuiXuLongCycles.two_columns_W2prime_iff_same_column`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/QiCuiXuLongCycles.two_columns_W2prime_iff_same_column` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Liqun Qi, Chunfeng Cui and Yi Xu (2026). *A Weak Condition for Limited Augmented Zarankiewicz Numbers*. DOI: [10.3390/math14173052](https://doi.org/10.3390/math14173052). URL: <https://arxiv.org/abs/2607.07071v4>.

*Commentary.*

In two columns, assume half-disjointness from the one-edge set and one-edge incidences in both endpoint rows of every edge spanning both columns. Then W2′ is avoided exactly when every selected two-edge stays in one column.

A two-edge using both columns must use distinct rows to leave a one-edge in each row. Those incidences fill both opposite cells and trigger W2′. If every two-edge stays in one column, there is no nondegenerate edge to trigger W2′.

A limited witness preserving W2′ with a dependency cycle requires at least three columns. The cyclic family above addresses the existence question for general augmented graphs.

## References

- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.Cell`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.Configuration`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.TwoEdge`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.W1`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.W2`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.W2prime`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.W3`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.claim`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.complementary`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.contractedDependency`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.contractionBlock`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.cyclic`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.cyclic_violates_W2`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.dependency`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.displayedLength`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.form`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.halves`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.hasDependencyCycle`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.hasSOS`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.irreducible`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.limited`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.limited_row_nonempty`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.next`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.nondegenerate`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.occupied`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.opposite`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.oppositeBetween`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.result`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.simplicity`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.two_columns_W2prime_iff_same_column`
- Truth anchor: `D5/S3/QuadraticForms/QiCuiXuLongCycles.vertexDisjoint`
