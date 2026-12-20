# Left and right rotations of record attachments

## Abstract

The forward map shifts the parents of the positive records one position to the left and puts the first parent 0 at the end. The inverse shifts right. Both maps retain the same rooted labelled blocks. Internal vertices are fixed by the head permutation, while block heads cycle through 0 and the largest label. The inverse cycles in the opposite direction.

**Definition 1.1 (Forward rotation of trees).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Reattach a tree with no doubly record-covering pair using rotateParent.

**Definition 1.2 (Reverse rotation of trees).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Reattach a tree whose largest label has parent 0 using unrotateParent.

**Theorem 1.3 (Landing in the target class).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_last_parent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_last_parent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every source tree the largest label has parent 0 after forward rotation.

**Theorem 1.4 (Landing in the source class).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_noPair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_noPair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every tree whose largest label has parent 0, the reverse rotation has no doubly record-covering pair.

**Theorem 1.5 (Round trip from the source).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_rotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every source tree, reverse rotation after forward rotation recovers the original parent-map tree.

**Theorem 1.6 (Round trip from the target).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_unrotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_unrotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every tree whose largest label has parent 0, forward rotation after reverse rotation recovers the original parent-map tree.

**Definition 1.7 (The parent-map equivalence).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.directBijection`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.directBijection` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every natural m, on labels from 0 through m + 1, the two rotations give inverse maps between the no-pair subtype and the subtype whose largest label has parent 0.

**Definition 1.8 (The internal parent map).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.cutParent`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.cutParent` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

At each block head the cut map returns the head itself, and at each internal vertex it returns the original parent.

**Theorem 1.9 (The cut trees are the record blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.cut_reaches_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.cut_reaches_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For any vertex x and any head y, iterating the cut parent map reaches y from x exactly when y is the original block head of x.

**Theorem 1.10 (Left rotation fixes the cut forest).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_cutParent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_cutParent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every source tree the left rotation has the same cut parent function as the original.

**Theorem 1.11 (Right rotation fixes the cut forest).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_cutParent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_cutParent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every tree whose largest label has parent 0, the reverse rotation has the same cut parent function as the original.

**Definition 1.12 (The published record-code entry).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.recordCode`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.recordCode` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For any label except 0 and the largest label, the entry at an internal vertex is its parent and the entry at a record is the parent of the next larger record.

**Theorem 1.13 (Agreement with the record code).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_parent_eq_recordCode`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_parent_eq_recordCode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every tree with no doubly record-covering pair and every label other than 0 and the largest, the rotated parent equals that tree's record-code entry.

**Definition 1.14 (Number of children of a vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.childCount`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.childCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Count the nonzero labels whose parent is the given vertex.

**Theorem 1.15 (Left rotation preserves all child counts).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_childCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_childCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every tree with no doubly record-covering pair and every vertex, the forward rotation preserves the child count.

**Theorem 1.16 (Right rotation preserves all child counts).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_childCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_childCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every tree whose largest label has parent 0 and every vertex, the reverse rotation preserves the child count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.childCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.cutParent`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.cut_reaches_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.directBijection`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.recordCode`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_childCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_cutParent`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_last_parent`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_parent_eq_recordCode`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.rotate_unrotate`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_childCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_cutParent`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_noPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation.unrotate_rotate`
- Dependency: [D5/S3/Combinatorics/Graph/TreeRecords/RecordBlocks](RecordBlocks.md)
