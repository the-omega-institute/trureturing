# Record blocks and legal reattachment

## Abstract

The maximum on a parent path identifies its record block. Attachment to earlier blocks reconstructs a rooted tree on the same internal edges.

**Definition 1.1 (Vertex labels).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Label`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Label` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For each natural n the vertex type is Fin (n + 1), ordered by label.

**Definition 1.2 (Parent-map trees).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Tree`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Tree` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A tree has a parent map on the label type fixing 0. From each vertex, some nonnegative number of parent steps reaches 0.

**Definition 1.3 (Parent reachability).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Reaches`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Reaches` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A vertex y is reachable from x under p exactly when some nonnegative iterate of p sends x to y. This is CayleyParent.Hits from the frozen RootedCoordinates module, whose hits_refl, hits_step and hits_trans supply zero-step, one-step and concatenated reachability.

**Theorem 1.4 (First step of a parent path).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.eq_or_parent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.eq_or_parent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

If y is reachable from x, then y equals x or is reachable from p(x).

**Definition 1.5 (Distance to the root in parent steps).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The height of x is the least nonnegative number of parent steps taking x to 0.

**Theorem 1.6 (Reaching the root at the height).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.iterate_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.iterate_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Applying the parent map to x exactly height(x) times gives 0.

**Theorem 1.7 (Zero height).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A vertex has height zero exactly when it is the root.

**Theorem 1.8 (Height of the parent).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_parent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_parent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The parent's height equals the vertex's height minus one with natural subtraction.

**Theorem 1.9 (Strict height decrease).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_parent_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_parent_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The parent of any nonroot vertex has strictly smaller height.

**Theorem 1.10 (Height after iteration).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_iterate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

After k parent steps from x the height is height(x) minus k, truncated at zero.

**Theorem 1.11 (No return from the parent).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.not_reaches_from_parent_self`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.not_reaches_from_parent_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For a nonroot vertex x, the parent path from its parent never returns to x.

**Definition 1.12 (Block head).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The block head of x is the maximum label among the first n + 1 iterates of its parent map, starting at x.

**Theorem 1.13 (The maximum occurs on the path).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_reached`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_reached` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The block head is reachable from its vertex by following parent edges.

**Theorem 1.14 (An upper bound on reachable labels).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.le_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.le_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Every vertex reachable from x has label at most the block head of x.

**Theorem 1.15 (The vertex lies below its head).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.le_block_self`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.le_block_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The label of x is at most the label of its block head.

**Theorem 1.16 (The root's block head).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The block head of 0 is 0.

**Theorem 1.17 (Path maximum recursion).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_eq_max`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_eq_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The block head of x is the maximum of x and the block head of its parent.

**Definition 1.18 (Positive records).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Record`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Record` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A positive label is a record if it exceeds every label reachable from its parent.

**Theorem 1.19 (Records via the parent's head).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.record_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.record_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A vertex is a record exactly when the block head of its parent is strictly smaller than the vertex.

**Theorem 1.20 (Positive fixed points are records).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.record_of_block_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.record_of_block_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A nonzero vertex equal to its block head is a record.

**Theorem 1.21 (Block heads are fixed points).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A vertex equal to its block head is either the root or a positive record, and conversely.

**Definition 1.22 (Deciding whether a vertex is a record).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.instDecidableRecord`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.instDecidableRecord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The comparison between a label and its parent's block head decides the positive-record predicate.

**Theorem 1.23 (Heads of heads).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_idempotent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_idempotent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Taking the block head twice gives the same result as taking it once.

**Theorem 1.24 (Parent within a block).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_parent_eq_of_internal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_parent_eq_of_internal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

When a vertex differs from its head, it and its parent have the same head.

**Theorem 1.25 (The largest label heads a block).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_top`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The largest label is its own block head.

**Definition 1.26 (Consecutive block heads).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Consecutive`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Consecutive` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Both labels are heads, the first is smaller, and every head larger than the first is at least the second. This includes 0 as a boundary head.

**Definition 1.27 (Doubly record-covering pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.DoublyRecordCovering`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.DoublyRecordCovering` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Both labels are positive records, the first is smaller, no other positive record lies strictly between them, and the first is reachable from the parent of the second.

**Definition 1.28 (Trees with no doubly record-covering pair).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.NoPair`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.NoPair` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For all labels a and b the doubly record-covering predicate at (a,b) is false.

**Theorem 1.29 (Identifying a predecessor).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.consecutive_of_next_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.consecutive_of_next_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

If heads a and b satisfy a < b and every head below b is at most a, then a and b are consecutive.

**Theorem 1.30 (Every smaller head lies below the predecessor).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.prev_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.prev_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

If a and b are consecutive, every head below b is at most a.

**Theorem 1.31 (Attachment bound for consecutive heads).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.attachment_le_of_consecutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.attachment_le_of_consecutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

If a and b are consecutive, then the block head of the parent of b is at most a.

**Theorem 1.32 (Ancestry through the preceding block).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.pair_iff_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.pair_iff_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A pair is doubly record-covering exactly when its smaller head is positive, the heads are consecutive, and the parent of the larger head lies in the smaller head's block.

**Theorem 1.33 (Allowed attachments in the source class).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.noPair_iff_earlier`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.noPair_iff_earlier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

There is no doubly record-covering pair exactly when, for each consecutive a and b with a positive, the parent of b belongs to a block headed strictly below a.

**Definition 1.34 (Earlier-block reattachment).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.LegalReattachment`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.LegalReattachment` (`✓ std3`).

*Citation.* Adrián Lillo, Mercedes Rosas, and Stefan Trandafir (2025). *On the enumeration of records of rooted trees and rooted forests*. DOI: [10.48550/arXiv.2510.12536](https://doi.org/10.48550/arXiv.2510.12536). URL: <https://arxiv.org/abs/2510.12536v1>.

*Commentary.*

A replacement parent map fixes 0, agrees with the original on each internal vertex and sends each positive head into a block with smaller head.

**Theorem 1.35 (Paths inside the blocks survive).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reaches_block_of_internal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reaches_block_of_internal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Any parent map agreeing at every internal vertex still has a path from each x to its original block head.

**Definition 1.36 (The reattached tree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Use the legal replacement map as parent. The original path to each head is intact and inter-block steps strictly decrease head labels, so every vertex reaches 0.

**Theorem 1.37 (Parent of the reattached tree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_parent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_parent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The parent function of the reattached tree is the replacement map.

**Theorem 1.38 (The block-head map is unchanged).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For each vertex, legal reattachment leaves the block head unchanged.

**Theorem 1.39 (The set of records is unchanged).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_record`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_record` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For each label, being a positive record after legal reattachment is equivalent to being a positive record before it.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Consecutive`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.DoublyRecordCovering`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Label`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.LegalReattachment`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.NoPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Reaches`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Record`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.Tree`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.attachment_le_of_consecutive`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_eq_max`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_idempotent`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_parent_eq_of_internal`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_reached`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_top`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.block_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.consecutive_of_next_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.eq_or_parent`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_eq_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_iterate`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_parent`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.height_parent_lt`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.instDecidableRecord`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.iterate_height`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.le_block`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.le_block_self`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.noPair_iff_earlier`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.not_reaches_from_parent_self`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.pair_iff_attachment`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.prev_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reaches_block_of_internal`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_block`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_parent`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.reattach_record`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.record_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks.record_of_block_eq`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/RootedCoordinates](../CayleyColoring/RootedCoordinates.md)
