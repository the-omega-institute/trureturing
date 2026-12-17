# A five-element counterexample to Mitrović’s Conjecture 5.1

## Abstract

Mitrović’s Conjecture 5.1 fails on the increasing listing of two descending parity chains.

**Definition 1.1 (The conjecture for reversing listings).**

Lean statement: `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.claim` (`✓ std3`).

*Citation.* Stefan Mitrović (2025). *Linear function of a poset*. DOI: [10.48550/arXiv.2504.20975](https://doi.org/10.48550/arXiv.2504.20975). URL: <https://arxiv.org/abs/2504.20975v1>.

*Commentary.*

A listing labels every element of a finite poset by its position. Transporting the order along this bijection preserves comparability at every pair of positions and gives a partial order on the indices with the identity listing.

A set of internal borders partitions the listing into consecutive blocks. Two positions belong to the same block exactly when they lie on the same side of each chosen border. The listing restricted to each block is a bijection onto its induced subposet. Compatibility requires every restricted listing to be a linear extension, so each pair in which a later element lies below an earlier one must have a border between the two positions.

A listing is reversing when every internal border occurs in an inclusion-minimal compatible set. Each compatible set T contributes the sign (−1) raised to the number of internal borders missing from T. The conjecture asserts that the sum of these signs is nonzero for every reversing listing.

**Theorem 1.2 (Two descending chains give a reversing listing with zero Euler character).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/mitrovic-2025-conjecture-5-1` (refuted) by `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mitrovic-2025-conjecture-5-1","declaration_gid":"D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Stefan Mitrović (2025). *Linear function of a poset*. DOI: [10.48550/arXiv.2504.20975](https://doi.org/10.48550/arXiv.2504.20975). URL: <https://arxiv.org/abs/2504.20975v1>.

*Commentary.*

Use the disjoint chains 5 < 3 < 1 and 4 < 2 and list the labels as (1, 2, 3, 4, 5). With one-based numbering of borders, reversed pairs at distance two require hits on {1, 2}, {2, 3}, and {3, 4}. The remaining reversed pair (1, 5) requires a hit on all four borders taken as an interval, which any set meeting those three requirements already achieves.

The inclusion-minimal compatible sets are {1, 3}, {2, 3}, and {2, 4}. Their union contains every border. The compatible family consists of these three pairs, all four triples, and the full set. Their signed contributions add to 3 − 4 + 1 = 0.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.result`
