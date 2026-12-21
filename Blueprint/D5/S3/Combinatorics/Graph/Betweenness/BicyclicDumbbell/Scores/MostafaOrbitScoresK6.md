# Ordered six-core score representatives

## Abstract

The ordered six-core score keys agree up to permutation with the packed coverage list of 125 representatives.

**Theorem 1.1 (Score obligations under permutation).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/ScorePredicate.scoresOn_perm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/ScorePredicate.scoresOn_perm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Permuting a key list preserves its strict score obligations. The endpoint checks the six-core permutation and applies the theorem to transport the ordered certificate rows to the packed representative keys. The endpoint proof checks each row using compact adjacency, geodesic and scaled score data and consumes the transported inequalities.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/ScorePredicate.scoresOn_perm`
