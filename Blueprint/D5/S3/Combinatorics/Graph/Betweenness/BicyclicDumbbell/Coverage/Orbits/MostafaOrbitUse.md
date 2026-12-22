# Five-core strict score certificate

## Abstract

The ordered five-core representative list contains 150 original representatives. Each representative is checked with its native score witness and threshold, and the blocks concatenate to the complete strict score certificate.

**Theorem 1.1 (Complete five-core certificate).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.fiveCoreScores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.fiveCoreScores`. ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The certificate retains the original ordering of `explicitOrbitKeys5`, the actual score vectors and thresholds in the eleven consecutive blocks, and the strict inequality `4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c` for every connected decoded representative.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.fiveCoreScores`
