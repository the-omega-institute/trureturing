# Counts for the rooted overlap

## Abstract

Counting swaps of adjacent intervals gives the overlap corrections for the two decreasing-pattern cutoffs.

**Definition 1.1 (Rooted nonidentity overlap).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.RootedNonidentityOverlap`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.RootedNonidentityOverlap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For positive n, take the nonidentity permutation words beginning at zero that split into two increasing position blocks and also interleave two increasing consecutive value intervals.

**Definition 1.2 (Bijection from cut triples to overlap words).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.rootedOverlapEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.rootedOverlapEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For positive n, each strictly increasing triple of labels from zero through n - 1 gives an overlap word by adding one to all three entries and using them as swap cuts. The word determines the cuts uniquely, and beginning at zero guarantees that all three cuts are positive.

**Theorem 1.3 (Cut test for avoiding a decreasing triple).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.survivesThree_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.survivesThree_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For positive n, the one-line successor of the word corresponding to a cut triple avoids a decreasing subsequence of length three exactly when the last cut is n and the lower swapped interval has length one.

**Theorem 1.4 (Cut test for containing a decreasing quadruple).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.containsFour_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.containsFour_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For positive n, the one-line successor of the word corresponding to a cut triple contains a decreasing subsequence of length four exactly when the last cut is below n and at least one swapped interval has length greater than one.

**Theorem 1.5 (Overlap size at the triple cutoff).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.card_overlap_survivesThree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.card_overlap_survivesThree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For positive n, the number of rooted nonidentity overlap words whose one-line successor avoids a decreasing triple is n - 2 in the natural numbers. Choosing the first cut fixes the other two.

**Theorem 1.6 (Overlap size among words containing a quadruple).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.card_overlap_containsFour`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.card_overlap_containsFour` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For positive n, the number of rooted nonidentity overlap words whose one-line successor contains a decreasing quadruple is C(n - 1, 3) - (n - 3). Among triples below n, exclude the consecutive triples, which have both swapped intervals of length one. Subtraction is in the natural numbers.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.RootedNonidentityOverlap`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.card_overlap_containsFour`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.card_overlap_survivesThree`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.containsFour_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.rootedOverlapEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCounts.survivesThree_iff`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap](ArcherBlockOverlap.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherOverlapCutCounts](ArcherOverlapCutCounts.md)
