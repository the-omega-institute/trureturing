# Osaye's average eccentricity conjecture for tournaments

## Abstract

An eight-vertex 2-connected tournament has average outward eccentricity 22/8. The equal-layer tournament has average 21/8.

**Definition 1.1 (Conjecture 4.1).**

$$claim \Leftrightarrow (\forall k \in \mathbb{N},\; \forall n \in \mathbb{N},\; (1 \le k \land \left(k \mid n \land 3 \cdot k \le n\right)) \Rightarrow \left(\forall R \in \operatorname{Fin}\left(n\right) \to \operatorname{Fin}\left(n\right) \to \operatorname{Prop},\; (\operatorname{IsTournament}\left(R\right) \land \operatorname{vertexConnected}\left(k, R\right)) \Rightarrow \left(\operatorname{averageEccentricity}\left(R\right) \le \operatorname{averageEccentricity}\left(\operatorname{comparison}\left(n, k\right)\right) \land \operatorname{averageEccentricity}\left(\operatorname{comparison}\left(n, k\right)\right) = \frac{n}{2 \cdot k} - \frac{1}{2} + \frac{6 \cdot k - 3}{n}\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.claim` (`✓ std3`).

*Citation.* Fadekemi Janet Osaye (2026). *Average eccentricity in k-connected tournaments*. DOI: [10.48550/arXiv.2610.35970](https://doi.org/10.48550/arXiv.2610.35970). URL: <https://arxiv.org/html/2610.35970v1#S4.Thmconjecture1>.

*Commentary.*

The relation R encodes a tournament on Fin n, with exactly one directed arc between each distinct pair and no loops. The predicate vertexConnected requires strong connectivity on the vertices outside every set of cardinality less than k. It includes deletion of the empty set.

The outward eccentricity of u is the maximum shortest directed distance from u over all destinations. Removing a closed segment from any walk with a repeated vertex gives the equivalence of the shortest-walk and shortest-path conventions. The distance is infinity for an unreachable destination. The input tournament is strong, so the average uses finite eccentricities. The comparison has layers of size k with arcs to the next layer and back to layers at least two earlier. Within each layer, arcs point from lower to higher vertex labels. The formula uses rational arithmetic on these distances and cardinalities.

**Theorem 1.2 (An eight-vertex counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/osaye-2026-tournament-average-eccentricity-conjecture-41` (refuted) by `D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"osaye-2026-tournament-average-eccentricity-conjecture-41","declaration_gid":"D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Fadekemi Janet Osaye (2026). *Average eccentricity in k-connected tournaments*. DOI: [10.48550/arXiv.2610.35970](https://doi.org/10.48550/arXiv.2610.35970). URL: <https://arxiv.org/html/2610.35970v1#S4.Thmconjecture1>.

*Commentary.*

Use five successive layers of sizes 1, 2, 2, 2, 1 with the same arc rule. For each deletion of at most one vertex, every ordered pair of survivors has a directed walk of length at most four in the induced tournament.

In each of the two tournaments, the proposed distance from a fixed source starts at zero and increases by at most one along each arc. Thus it is a lower bound on every directed walk length to that destination. Bounded walks of the proposed lengths give the upper bounds. The resulting row maxima in increasing vertex order are (4, 3, 3, 2, 3, 2, 3, 2) for the five layers and (3, 3, 2, 3, 2, 3, 2, 3) for the four equal layers.

The conjecture applies at k = 2 and n = 8. It would require 22/8 to be at most 21/8, the mean of the equal-layer tournament.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/SolidResolvingTournamentBase](../Walks/SolidResolvingTournamentBase.md)
- Dependency: [D5/S3/ConceptDynamics/GraphIrregularity/LinkIrregularTournamentExistence](../../../ConceptDynamics/GraphIrregularity/LinkIrregularTournamentExistence.md)
