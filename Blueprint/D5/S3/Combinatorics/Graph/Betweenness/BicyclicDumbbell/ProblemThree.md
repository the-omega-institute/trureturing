# Sharp bicyclic Goodman–Kruskal gamma bound

## Abstract

The canonical triangle dumbbell attains the proposed lower bound. A finite score certificate suffices to prove the bound and equality characterization for arbitrary connected bicyclic graphs.

**Theorem 1.1 (Positive denominator).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree.gamma_denominator_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree.gamma_denominator_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

For every connected finite simple graph of order at least ten with one more edge than vertices, the sum of concordant and discordant pairs for degree and native betweenness is positive.

**Theorem 1.2 (Sharp bound conditional on the finite score certificate).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree.mostafa_problem_3`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree.mostafa_problem_3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Assume that the finite subdivision cover check equals true. For every order n at least ten the canonical triangle dumbbell is connected, has n plus one edges and attains gamma equal to (10 minus n) divided by (n minus 2). Every connected finite simple graph with the same order and size has a positive gamma denominator and gamma at least this bound. Equality holds exactly for graphs isomorphic to the canonical graph. A graph with a leaf satisfies a strict inequality.

The leafless classification gives attainment and uniqueness. The count inequalities give strictness for graphs with a leaf at large orders, and the finite subdivision check gives strictness at the remaining orders.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree.gamma_denominator_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree.mostafa_problem_3`
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism](Leafless/LeaflessIsomorphism.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph](Leaves/MostafaLeafGraph.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover](Subdivision/MostafaCover.md)
