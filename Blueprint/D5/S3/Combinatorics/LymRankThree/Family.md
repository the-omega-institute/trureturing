# Maximal antichains and active vertices

## Abstract

Maximal antichains of rank at most three, LYM weight, and the graph on active vertices.

**Definition 1.1 (Rank-three maximal antichains).**

Lean statement: `D5/S3/Combinatorics/LymRankThree/Family.RankThreeMaximal`

*Formalization.* `D5/S3/Combinatorics/LymRankThree/Family.RankThreeMaximal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Horn, Adam Paprzycki, and Sebastian L. Walsh (2026). *Maximal antichains of small LYM weight*. DOI: [10.48550/arXiv.2612.22488](https://doi.org/10.48550/arXiv.2612.22488). URL: <https://arxiv.org/abs/2612.22488v1>.

*Commentary.*

For a family of subsets of a finite ground set, inclusion between two members forces equality. Every subset of the ground set is comparable by inclusion with a family member, and every member has cardinality at most three.

Maximality quantifies over the whole Boolean lattice. If the empty set belongs to the family, the family consists of that member alone.

**Definition 1.2 (LYM weight).**

Lean statement: `D5/S3/Combinatorics/LymRankThree/Family.lymWeight`

*Formalization.* `D5/S3/Combinatorics/LymRankThree/Family.lymWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Horn, Adam Paprzycki, and Sebastian L. Walsh (2026). *Maximal antichains of small LYM weight*. DOI: [10.48550/arXiv.2612.22488](https://doi.org/10.48550/arXiv.2612.22488). URL: <https://arxiv.org/abs/2612.22488v1>.

*Commentary.*

On a ground set of size N, each member of size k contributes 1 divided by the binomial coefficient N choose k. A family consisting of the empty set has weight one.

**Definition 1.3 (The graph of absent pairs).**

Lean statement: `D5/S3/Combinatorics/LymRankThree/Family.absentPairGraph`

*Formalization.* `D5/S3/Combinatorics/LymRankThree/Family.absentPairGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Horn, Adam Paprzycki, and Sebastian L. Walsh (2026). *Maximal antichains of small LYM weight*. DOI: [10.48550/arXiv.2612.22488](https://doi.org/10.48550/arXiv.2612.22488). URL: <https://arxiv.org/abs/2612.22488v1>.

*Commentary.*

A vertex is active when its singleton is absent from the family. Distinct active vertices are adjacent when their pair is absent. All members of size two or three use active vertices. When the empty set is absent, a triple of active vertices belongs to the family exactly when its three pairs are edges.

## References

- Truth anchor: `D5/S3/Combinatorics/LymRankThree/Family.RankThreeMaximal`
- Truth anchor: `D5/S3/Combinatorics/LymRankThree/Family.absentPairGraph`
- Truth anchor: `D5/S3/Combinatorics/LymRankThree/Family.lymWeight`
