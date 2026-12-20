# Kempe swaps and color permutations

## Abstract

Connected two-color subgraphs confine Kempe moves to global color permutations.

**Definition 1.1 (Two color classes).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/Swaps.twoColors`

*Formalization.* `D5/S3/Combinatorics/Graph/Kempe/Swaps.twoColors` (`✓ std3`).

*Citation.* Manoj Belavadi and Kathie Cameron (2025). *Kempe Changes in H-Free Graphs*. DOI: [10.48550/arXiv.2512.00695](https://doi.org/10.48550/arXiv.2512.00695). URL: <https://arxiv.org/abs/2512.00695v1>.

*Commentary.*

Take the union of the two color classes as a subset of vertices.

**Definition 1.2 (One Kempe swap).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/Swaps.Swap`

*Formalization.* `D5/S3/Combinatorics/Graph/Kempe/Swaps.Swap` (`✓ std3`).

*Citation.* Manoj Belavadi and Kathie Cameron (2025). *Kempe Changes in H-Free Graphs*. DOI: [10.48550/arXiv.2512.00695](https://doi.org/10.48550/arXiv.2512.00695). URL: <https://arxiv.org/abs/2512.00695v1>.

*Commentary.*

Choose two distinct labels and one connected component of their induced subgraph. Exchange those labels on its support and leave the other vertices fixed. The source and target are proper colorings into the same palette.

**Definition 1.3 (Kempe equivalence).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/Swaps.Equivalent`

*Formalization.* `D5/S3/Combinatorics/Graph/Kempe/Swaps.Equivalent` (`✓ std3`).

*Citation.* Manoj Belavadi and Kathie Cameron (2025). *Kempe Changes in H-Free Graphs*. DOI: [10.48550/arXiv.2512.00695](https://doi.org/10.48550/arXiv.2512.00695). URL: <https://arxiv.org/abs/2512.00695v1>.

*Commentary.*

Take the reflexive transitive closure of the swap relation. Reversing a swap keeps the same two-color subgraph and component because their vertex set is preserved.

**Theorem 1.4 (Kempe reachability preserves the coloring up to a permutation).**

Lean statement: `D5/S3/Combinatorics/Graph/Kempe/Swaps.exists_perm_of_equivalent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kempe/Swaps.exists_perm_of_equivalent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Manoj Belavadi and Kathie Cameron (2025). *Kempe Changes in H-Free Graphs*. DOI: [10.48550/arXiv.2512.00695](https://doi.org/10.48550/arXiv.2512.00695). URL: <https://arxiv.org/abs/2512.00695v1>.

*Commentary.*

Belavadi and Cameron's Lemma 1 uses the invariant color partition of a Kempe-frozen coloring. If each two-color induced subgraph is preconnected, every component chosen for a swap contains the entire two-color vertex set. The swap is therefore a global transposition. A permutation of labels preserves the hypothesis by pulling the two chosen labels back through its inverse. Induction on the finite swap sequence composes the successive transpositions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/Swaps.Equivalent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/Swaps.Swap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/Swaps.exists_perm_of_equivalent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kempe/Swaps.twoColors`
