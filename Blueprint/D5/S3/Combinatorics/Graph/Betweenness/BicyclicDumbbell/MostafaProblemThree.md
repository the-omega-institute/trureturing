# The triangle dumbbell minimizes bicyclic Goodman–Kruskal gamma

## Abstract

The sharp Goodman–Kruskal bound and unique attaining graph in Mostafa's Problem 3.

**Theorem 1.1 (Sharp bound and equality at every order from ten).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree.mostafa_problem_3`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree.mostafa_problem_3` (`✓ std3`). ∎

*Resolves.* `Problems/mostafa-2026-bicyclic-dumbbell` (proved) by `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree.mostafa_problem_3`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mostafa-2026-bicyclic-dumbbell","declaration_gid":"D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree.mostafa_problem_3","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Fix an order n of at least ten. The canonical graph on Fin n is the path on n vertices with chords closing its first and last triples into triangles. The two disjoint triangles are joined at their junctions by a path of n minus five edges. The canonical graph is connected, has n plus one edges, and has Goodman–Kruskal gamma equal to (10 minus n) divided by (n minus 2).

Every connected simple graph of order n with n plus one edges has gamma at least this value. Equality holds exactly when the graph is isomorphic to the canonical triangle dumbbell. The bound is strict whenever there is a degree-one vertex. The gamma denominator is positive for the canonical graph and for every graph being compared.

Betweenness is the unnormalized sum of fractions of shortest paths through the scored vertex over unordered pairs of distinct endpoints outside that vertex. Gamma divides the difference of the concordant and discordant counts by their sum. Ties in either coordinate contribute to neither count. The linear order on the finite vertex type selects one representative for each unordered comparison pair.

The comparison reduces to asking whether (n minus six) times the concordant count is at least four times the discordant count, with strictness and equality preserved. For graphs with leaves, zero scores at leaves and positive scores at vertices of degree at least three give pair-count bounds. The refined discordance bound handles order sixteen, and the degree and score counts handle every larger order. For orders ten through fifteen the proof reduces the cases left by the bounds to subdivision codes. The checked cover and exact shortest-path counts give strictness on 2,454 residual representatives and transfer it by graph isomorphism.

In the leafless case the total degree excess above two is two. With one degree-four vertex the graph consists of two cycles meeting at that vertex and gamma is one. With two degree-three vertices the classification gives a theta graph or two disjoint cycles joined by a path. The theta case is strict. In the joined-cycle case the comparison is exact at two triangles, and the path length is fixed by the order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree.mostafa_problem_3`
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore](FinalCore.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix](Scores/FourCorePrefix.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6](Scores/MostafaOrbitScoresK6.md)
