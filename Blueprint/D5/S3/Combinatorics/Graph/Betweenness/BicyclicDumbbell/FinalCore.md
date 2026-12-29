# Finite score obligations for the bicyclic gamma bound

## Abstract

Strict score inequalities on four finite key lists imply the sharp gamma theorem at every admissible order.

**Theorem 1.1 (Sufficiency of the representative scores).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.coverCheck_of_four_scores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.coverCheck_of_four_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Every candidate is isomorphic to a graph in the finite cover. Cuts and triangle guards resolve the skipped cases, and the core orders at most two are checked directly. For core orders three and five, the explicit orbit lists give representatives. The three-core head representative already satisfies the check. For core orders four and six, the packed endpoint coverage gives the representatives. The proof checks the permutations between the exported lists and the packed coverage lists. Strict scores for the connected decodings of these four residual lists therefore imply that the finite cover check equals true.

**Theorem 1.2 (Sharp bound from the four score hypotheses).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.mostafa_problem_3_of_four_scores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.mostafa_problem_3_of_four_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Assume the strict pair-count inequalities on the connected decodings of the three-core orbit tail, the four-core ordered list, the five-core orbit list and the six-core ordered list. At every order at least ten the canonical triangle dumbbell attains the stated bound, every connected bicyclic graph has gamma at least that bound with positive denominator, and equality holds exactly up to isomorphism. Graphs with a leaf satisfy strict inequality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.coverCheck_of_four_scores`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore.mostafa_problem_3_of_four_scores`
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse](Coverage/Orbits/MostafaOrbitUse.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer](Coverage/ScoreTransfer.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree](ProblemThree.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6](Scores/MostafaOrbitScoresK6.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full](Scores/Orbit5Full.md)
