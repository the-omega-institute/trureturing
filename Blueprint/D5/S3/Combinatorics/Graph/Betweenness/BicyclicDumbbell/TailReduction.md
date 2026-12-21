# The bicyclic gamma theorem from the four-core tail

## Abstract

The strict score condition on the remaining four-core representatives suffices for the sharp gamma bound at every order at least ten.

**Theorem 1.1 (Sharp bound under the remaining score condition).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/TailReduction.mostafa_problem_3_of_tail_scores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/TailReduction.mostafa_problem_3_of_tail_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Assume the strict score inequality for each connected decoding of the ordered four-core keys after the first six hundred entries. The canonical triangle dumbbell at order n at least ten is connected with n plus one edges, has positive gamma denominator, and attains gamma equal to (10 minus n) divided by (n minus 2). Every connected bicyclic graph at that order has positive denominator and gamma at least the bound. Equality is equivalent to graph isomorphism with the canonical dumbbell. A graph with a leaf satisfies strict inequality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/TailReduction.mostafa_problem_3_of_tail_scores`
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore](FinalCore.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix](Scores/FourCorePrefix.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6](Scores/MostafaOrbitScoresK6.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit3Full](Scores/Orbit3Full.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full](Scores/Orbit5Full.md)
