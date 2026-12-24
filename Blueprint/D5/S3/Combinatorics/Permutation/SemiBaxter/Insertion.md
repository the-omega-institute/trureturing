# Maximum insertion for 14-2-3 avoidance

## Abstract

Deleting the largest entry gives the parent of every nonempty 14-2-3 avoider.

**Definition 1.1 (The first pair is adjacent).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.Literal1423`

*Formalization.* `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.Literal1423` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

A word contains 14-2-3 if there are positions a, a+1, c, d in increasing order with values w[a] < w[c] < w[d] < w[a+1].

**Theorem 1.2 (One-based words).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.literal_word_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.literal_word_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

Adding one to each value of a permutation of Fin n gives a permutation word of 1 through n. The occurrence predicate is preserved in both directions.

**Theorem 1.3 (Legal gaps for a new maximum).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.avoids_insertMax_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.avoids_insertMax_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

The child avoids 14-2-3 exactly when the parent avoids it and the new maximum is placed at the front or after an active entry. An entry is active when the larger entries to its right are decreasing.

Any occurrence created by maximum deletion uses the newly adjacent pair. Inserting the deleted maximum as the larger entry of that pair witnesses an occurrence in the original permutation. The position of the maximum then determines a unique parent and gap.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.Literal1423`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.avoids_insertMax_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion.literal_word_iff`
