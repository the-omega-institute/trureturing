# Total rainbow connection at six

## Abstract

TotalRainbowConnectionSix

**Definition 1.1 (Directed paths).**

$$\forall V \in Type,\; \forall R \in V \to V \to Prop,\; \forall u \in V,\; \forall v \in V,\; \operatorname{DirectedPath}\left(R, u, v\right) = \{t : \operatorname{List}\left(V\right) \mid \operatorname{IsChain}\left(R, \left(u :: t\right)\right) \land \left(\operatorname{Nodup}\left(\left(u :: t\right)\right) \land \operatorname{getLastOption}\left(\left(u :: t\right)\right) = \operatorname{some}\left(v\right)\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.DirectedPath` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hui Lei, Henry Liu, Colton Magnant, and Yongtang Shi (2018). *Total rainbow connection of digraphs*. DOI: [10.1016/j.dam.2017.10.016](https://doi.org/10.1016/j.dam.2017.10.016). URL: <https://arxiv.org/abs/1701.04283v2>.

*Commentary.*

A path from u to v consists of the source u followed by a tail t. Consecutive vertices follow the arc relation, the full list has distinct vertices, and its last vertex is v. The path length is the length of t. The empty tail gives the zero-arc path from a vertex to itself. In the formula, getLastOption denotes getLast?.

**Definition 1.2 (Total rainbow connection number).**

$$\forall V \in Type,\; \forall R \in V \to V \to Prop,\; \operatorname{totalRainbowConnectionNumber}\left(R\right) = \operatorname{sInf}\left(\{k : Nat \mid \exists c \in \operatorname{TotalColouring}\left(R, k\right),\; \operatorname{TotalRainbowConnected}\left(c\right)\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.totalRainbowConnectionNumber` (`✓ std3`).

*Citation.* Hui Lei, Henry Liu, Colton Magnant, and Yongtang Shi (2018). *Total rainbow connection of digraphs*. DOI: [10.1016/j.dam.2017.10.016](https://doi.org/10.1016/j.dam.2017.10.016). URL: <https://arxiv.org/abs/1701.04283v2>.

*Commentary.*

A total colouring assigns a palette colour to every vertex and every arc of R. A path is total rainbow when the colours of its arcs and internal vertices are pairwise distinct. A colouring connects R if it provides such a path for every ordered pair. The number is the natural infimum of the palette sizes admitting such a colouring. The defining set may be empty on general relations. The theorem exhibits attainment on its tournament.

**Definition 1.3 (Strong total rainbow connection number).**

$$\forall V \in Type,\; \forall R \in V \to V \to Prop,\; \operatorname{strongTotalRainbowConnectionNumber}\left(R\right) = \operatorname{sInf}\left(\{k : Nat \mid \exists c \in \operatorname{TotalColouring}\left(R, k\right),\; \operatorname{StronglyTotalRainbowConnected}\left(c\right)\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.strongTotalRainbowConnectionNumber` (`✓ std3`).

*Citation.* Hui Lei, Henry Liu, Colton Magnant, and Yongtang Shi (2018). *Total rainbow connection of digraphs*. DOI: [10.1016/j.dam.2017.10.016](https://doi.org/10.1016/j.dam.2017.10.016). URL: <https://arxiv.org/abs/1701.04283v2>.

*Commentary.*

A strong total rainbow colouring provides, for each ordered pair, a total rainbow path of minimum length among all directed paths for that pair. The number is the natural infimum over palette sizes admitting such a colouring. It is attained on the tournament in the theorem.

**Theorem 1.4 (Both minima equal six).**

$$\exists n \in Nat,\; \exists k \in Nat,\; \exists R \in \operatorname{Fin}\left(n\right) \to \operatorname{Fin}\left(n\right) \to Prop,\; n = 8 \land \left(k = 6 \land \left(4 \le k \land \left(k \le 2 \cdot n - 4 \land \left(\operatorname{Even}\left(k\right) \land \left(\operatorname{IsTournament}\left(R\right) \land \left(\left(\forall u \in \operatorname{Fin}\left(n\right),\; \forall v \in \operatorname{Fin}\left(n\right),\; \operatorname{Nonempty}\left(\operatorname{DirectedPath}\left(R, u, v\right)\right)\right) \land \left(\operatorname{totalRainbowConnectionNumber}\left(R\right) = k \land \operatorname{strongTotalRainbowConnectionNumber}\left(R\right) = k\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.result` (`✓ std3`). ∎

*Resolves.* `Problems/lei-liu-magnant-shi-2017-tournament-total-rainbow` (proved) by `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lei-liu-magnant-shi-2017-tournament-total-rainbow","declaration_gid":"D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hui Lei, Henry Liu, Colton Magnant, and Yongtang Shi (2018). *Total rainbow connection of digraphs*. DOI: [10.1016/j.dam.2017.10.016](https://doi.org/10.1016/j.dam.2017.10.016). URL: <https://arxiv.org/abs/1701.04283v2>.

*Commentary.*

One strongly connected tournament of order eight gives an affirmative answer to both questions in Problem 20. A six-colour assignment gives a total rainbow geodesic for every ordered pair. The path table checks adjacency, distinct vertices, distinct colours on all arcs and internal vertices, and the absence of a shorter directed path.

With at most five colours, a total rainbow path can have at most three arcs. Six ordered pairs have unique three-arc paths and no shorter paths. Their colour constraints force the pair made of the colour of vertex 3 and the colour of arc 3 to 6 to equal the pair made of the colour of vertex 5 and the colour of arc 5 to 7. The forced path from 3 through 6 and 5 to 7 requires the colour of arc 3 to 6 to differ from both colours in the second pair. This contradiction excludes every palette of size at most five even for ordinary total rainbow connection.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.DirectedPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.strongTotalRainbowConnectionNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.totalRainbowConnectionNumber`
- Dependency: [D5/S3/ConceptDynamics/GraphIrregularity/LinkIrregularTournamentExistence](../../../../ConceptDynamics/GraphIrregularity/LinkIrregularTournamentExistence.md)
