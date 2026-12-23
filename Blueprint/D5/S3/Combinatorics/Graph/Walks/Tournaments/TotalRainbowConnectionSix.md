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

A total colouring assigns a palette colour to every vertex and every arc of R. A path is total rainbow when the colours of its arcs and internal vertices are pairwise distinct. A colouring connects R if it provides such a path for every ordered pair. The number is the natural infimum of the palette sizes admitting such a colouring. The defining set may be empty on general relations. The theorem exhibits attainment on every tournament in the family.

**Definition 1.3 (Strong total rainbow connection number).**

$$\forall V \in Type,\; \forall R \in V \to V \to Prop,\; \operatorname{strongTotalRainbowConnectionNumber}\left(R\right) = \operatorname{sInf}\left(\{k : Nat \mid \exists c \in \operatorname{TotalColouring}\left(R, k\right),\; \operatorname{StronglyTotalRainbowConnected}\left(c\right)\}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.strongTotalRainbowConnectionNumber` (`✓ std3`).

*Citation.* Hui Lei, Henry Liu, Colton Magnant, and Yongtang Shi (2018). *Total rainbow connection of digraphs*. DOI: [10.1016/j.dam.2017.10.016](https://doi.org/10.1016/j.dam.2017.10.016). URL: <https://arxiv.org/abs/1701.04283v2>.

*Commentary.*

A strong total rainbow colouring provides, for each ordered pair, a total rainbow path of minimum length among all directed paths for that pair. The number is the natural infimum over palette sizes admitting such a colouring. It is attained on every tournament in the family.

**Theorem 1.4 (Both minima equal six at every order at least eight).**

$$\forall n \in Nat,\; \forall hn \in 8 \le n,\; \exists R \in \operatorname{FamilyVertex}\left(\left(n - 8\right)\right) \to \operatorname{FamilyVertex}\left(\left(n - 8\right)\right) \to Prop,\; \operatorname{card}\left(\operatorname{FamilyVertex}\left(\left(n - 8\right)\right)\right) = n \land \left(\operatorname{IsTournament}\left(R\right) \land \left(\left(\forall u \in \operatorname{FamilyVertex}\left(\left(n - 8\right)\right),\; \forall v \in \operatorname{FamilyVertex}\left(\left(n - 8\right)\right),\; \operatorname{Nonempty}\left(\operatorname{DirectedPath}\left(R, u, v\right)\right)\right) \land \left(\operatorname{totalRainbowConnectionNumber}\left(R\right) = 6 \land \operatorname{strongTotalRainbowConnectionNumber}\left(R\right) = 6\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.familyAtOrder` (`✓ std3`). ∎

*Resolves.* `Problems/lei-liu-magnant-shi-2017-tournament-total-rainbow` (proved) by `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.familyAtOrder`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lei-liu-magnant-shi-2017-tournament-total-rainbow","declaration_gid":"D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.familyAtOrder","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hui Lei, Henry Liu, Colton Magnant, and Yongtang Shi (2018). *Total rainbow connection of digraphs*. DOI: [10.1016/j.dam.2017.10.016](https://doi.org/10.1016/j.dam.2017.10.016). URL: <https://arxiv.org/abs/1701.04283v2>.

*Commentary.*

For n ≥ 8 the carrier FamilyVertex (n − 8) is Fin 7 ⊕ Fin ((n − 8) + 1). Replace base vertex 7 by the ordered second summand, with arcs from smaller to larger indices. The existential witness R is familyArc, which inherits the base orientation on every other pair.

The six-colouring lifts base rainbow geodesics between distinct fibres. A competing path projects to a base path of no greater length after deleting repetitions. Within the ordered fibre, a self pair uses the empty path and an increasing pair uses its direct arc. A decreasing pair uses the rainbow path through base vertices 2 and 5. A two-arc shortcut would require an increasing chain or opposite base arcs between vertex 7 and the same outside vertex.

With at most five colours, a rainbow path has at most three arcs. The six selected base pairs have distance three and unique three-arc paths with both internal vertices outside the replacement fibre. Fix a representative of vertex 7. Projection cannot shorten any candidate rainbow path for these pairs, so the unique base paths and their singleton internal fibres force the corresponding lifted paths.

The forced paths equate the pair of colours of vertex 3 and arc 3 to 6 with the pair of colours of vertex 5 and the arc from 5 to the representative of 7. The forced path through 3, 6 and 5 to that representative requires the colour of arc 3 to 6 to differ from both colours of the second pair. Thus six is the least feasible palette size for ordinary and strong connection. It is even and lies between 4 and 2n − 4 throughout the stated range.

The family admission is tracked at https://github.com/the-omega-institute/trureturing/issues/42068.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.DirectedPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.familyAtOrder`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.strongTotalRainbowConnectionNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.totalRainbowConnectionNumber`
- Dependency: [D5/S3/ConceptDynamics/GraphIrregularity/LinkIrregularTournamentExistence](../../../../ConceptDynamics/GraphIrregularity/LinkIrregularTournamentExistence.md)
