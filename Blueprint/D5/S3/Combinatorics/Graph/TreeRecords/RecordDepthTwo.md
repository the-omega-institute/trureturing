# Two-component forests from the sum of record depths

## Abstract

The second column of Lillo, Rosas and Trandafir's Table 4 counts two-component forests on the positive labels. The index n counts those labels, with the distinguished root represented by 0.

**Definition 1.1 (Sum of record depths).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.graphDepthSum`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.graphDepthSum` (`✓ std3`).

*Citation.* Adrián Lillo, Mercedes Rosas, and Stefan Trandafir (2025). *On the enumeration of records of rooted trees and rooted forests*. DOI: [10.48550/arXiv.2510.12536](https://doi.org/10.48550/arXiv.2510.12536). URL: <https://arxiv.org/abs/2510.12536v1>.

*Commentary.*

On the graph tree, a positive vertex is a record if its label exceeds every strict ancestor on the unique path to 0. Sum the graph distances to 0 over exactly these vertices. Path length counts edges.

**Definition 1.2 (Rooted graph trees of record-depth sum two).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.Trees`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.Trees` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Adrián Lillo, Mercedes Rosas, and Stefan Trandafir (2025). *On the enumeration of records of rooted trees and rooted forests*. DOI: [10.48550/arXiv.2510.12536](https://doi.org/10.48550/arXiv.2510.12536). URL: <https://arxiv.org/abs/2510.12536v1>.

*Commentary.*

Take connected acyclic simple graphs on the labels 0 through n with the fixed root 0 and record-depth sum equal to two.

**Definition 1.3 (Labelled forests with two connected components).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.Forests`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.Forests` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Adrián Lillo, Mercedes Rosas, and Stefan Trandafir (2025). *On the enumeration of records of rooted trees and rooted forests*. DOI: [10.48550/arXiv.2510.12536](https://doi.org/10.48550/arXiv.2510.12536). URL: <https://arxiv.org/abs/2510.12536v1>.

*Commentary.*

Take acyclic simple graphs on the positive labels 1 through n. The type of connected components has cardinality two. Isolated vertices count, and the two components are unordered and carry no root data. In Lean, Fin n embeds in Fin (n + 1) by sending x to x.succ.

**Definition 1.4 (Delete the root and reattach at the maxima).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.recordDepthTwoEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.recordDepthTwoEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Adrián Lillo, Mercedes Rosas, and Stefan Trandafir (2025). *On the enumeration of records of rooted trees and rooted forests*. DOI: [10.48550/arXiv.2510.12536](https://doi.org/10.48550/arXiv.2510.12536). URL: <https://arxiv.org/abs/2510.12536v1>.

*Commentary.*

Every root child contributes one. A deeper record and its root-child ancestor contribute at least three together. Hence a tree of record-depth sum two has exactly two root children and all records are root children. After deleting 0, the components are the two record blocks, headed by their maximum labels.

The forward map restricts adjacency to the positive labels. The inverse adds 0 and joins it to precisely the maximum label of each component. It preserves every edge and non-edge between positive labels. The maxima are the two root children and the only positive records in the reconstructed tree.

Deleting the added root returns the original labelled forest. Reattaching a deleted root restores exactly the original incident edges. All positive-label edges agree in both round trips, so the round trips are equalities of the labelled graphs.

**Theorem 1.5 (The depth-two column counts two-component forests).**

$$\forall (n : \mathbb{N}), \operatorname{card}\left(\operatorname{Trees}\left(n\right)\right) = \operatorname{card}\left(\operatorname{Forests}\left(n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.card_eq` (`✓ std3`). ∎

*Resolves.* `Problems/lillo-rosas-trandafir-2025-table-4-record-depth-two` (proved) by `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.card_eq`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lillo-rosas-trandafir-2025-table-4-record-depth-two","declaration_gid":"D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.card_eq","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Adrián Lillo, Mercedes Rosas, and Stefan Trandafir (2025). *On the enumeration of records of rooted trees and rooted forests*. DOI: [10.48550/arXiv.2510.12536](https://doi.org/10.48550/arXiv.2510.12536). URL: <https://arxiv.org/abs/2510.12536v1>.

*Commentary.*

Taking the cardinality of each side of the labelled graph equivalence gives the equality for every natural n. The Table 4 range is n at least one. At n equal to one both classes are empty.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.Forests`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.Trees`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.card_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.graphDepthSum`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/RecordDepthTwo.recordDepthTwoEquiv`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/RootedCoordinates](../CayleyColoring/RootedCoordinates.md)
- Dependency: [D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection](DuchiLilloRecordBijection.md)
