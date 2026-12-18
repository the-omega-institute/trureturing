# Up-color domination and Roman domination

## Abstract

Roman domination bounds up-color domination on trees. For natural numbers a and b with 2 ≤ a and 2 ≤ b, a finite simple graph has up-color and Roman minima (a, b) exactly when b ≤ 2a.

Garrido-Vizuete, Guevara, Márquez and Robles ask the tree question in Problem 5.6 of arXiv:2502.07248v1, Section 5, printed and PDF page 22. The immediately following paragraph begins “Additionally” and asks for pairs of minima on finite simple graphs. The graph convention in Section 1 permits disconnected graphs. Sections 1–2 define the up-color minima. Section 4, p. 11, gives the Roman definition and the clique values. [Numbered tree question](https://arxiv.org/html/2502.07248v1#S5.Thmtheorem6) · [Adjacent pairs paragraph](https://arxiv.org/html/2502.07248v1#S5.p7.1)

**Definition 1.1 (Minimum up-color domination weight).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.upColorWeight`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.upColorWeight` (`✓ std3`).

*Citation.* María A. Garrido-Vizuete, Mucuy–kak Guevara, Alberto Márquez, Rafael Robles (2025). *Domination on vertex–weighted graphs induced by a coloring*. DOI: [10.48550/arXiv.2502.07248](https://doi.org/10.48550/arXiv.2502.07248). URL: <https://arxiv.org/abs/2502.07248v1>.

*Commentary.*

A proper coloring assigns nonnegative integers to a finite simple undirected graph. A feasible set contains positive-labeled vertices. Every outside vertex has a neighbor in the set with strictly greater label. The weight is the sum of colors in the set.

The paper first minimizes over feasible sets for a fixed coloring and then over proper colorings. The Lean definition takes the infimum over all feasible pairs. Distinct positive colors and the entire vertex set supply a feasible pair, so this natural-number infimum is attained.

**Definition 1.2 (Roman domination number).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.romanNumber`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.romanNumber` (`✓ std3`).

*Citation.* María A. Garrido-Vizuete, Mucuy–kak Guevara, Alberto Márquez, Rafael Robles (2025). *Domination on vertex–weighted graphs induced by a coloring*. DOI: [10.48550/arXiv.2502.07248](https://doi.org/10.48550/arXiv.2502.07248). URL: <https://arxiv.org/abs/2502.07248v1>.

*Commentary.*

A Roman labeling takes values zero, one or two and every zero has a neighbor labeled two. The Roman number minimizes the sum over all vertices. The all-ones labeling makes the set of costs nonempty.

**Theorem 1.3 (Problem 5.6 on trees).**

$$\forall T \in \operatorname{FiniteTrees}, \operatorname{upColorWeight}\left(T\right) \le \operatorname{romanNumber}\left(T\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.problem_5_6` (`✓ std3`). ∎

*Resolves.* `Problems/garrido-2025-up-color-domination-problem-5-6` (proved) by `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.problem_5_6`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"garrido-2025-up-color-domination-problem-5-6","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.problem_5_6","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* María A. Garrido-Vizuete, Mucuy–kak Guevara, Alberto Márquez, Rafael Robles (2025). *Domination on vertex–weighted graphs induced by a coloring*. DOI: [10.48550/arXiv.2502.07248](https://doi.org/10.48550/arXiv.2502.07248). URL: <https://arxiv.org/abs/2502.07248v1>.

*Commentary.*

In a connected graph with at least two vertices, a Roman optimum can be chosen with a label two. If an optimum has no two, it is all ones. Changing the endpoints of an edge to two and zero preserves the cost and gives the sole zero a two-neighbor.

GPT Pro supplied the bipartite construction. Orient the bipartition A, B so that A contains a Roman-two vertex. Color A with one, Roman-twos in B with two, and the rest of B with zero. All edges cross the partition, so this is proper. Select every Roman-two vertex, every Roman-one vertex in A, and one neighbor in A for each Roman-one vertex in B. These neighbors exist by connectedness and the presence of at least two vertices.

An omitted vertex in A has Roman label zero and sees a selected two in B. An omitted zero in B sees a selected Roman-two vertex in A, whose color is one. An omitted Roman-one vertex in B sees its chosen neighbor of color one. Every selected vertex has positive color.

The cost is the number of distinct selected vertices in A plus twice the number of Roman-twos in B. The chosen neighbors contribute at most the number of Roman-ones in B, even when choices overlap. The construction thus saves one unit per Roman-two vertex in A compared with the Roman optimum. This proves the strict bound on finite nontrivial connected bipartite graphs.

On a singleton, both minima are one. The sole vertex must have positive Roman label and must also be selected with positive color. A finite tree is connected and bipartite, so the strict case and the singleton case give the displayed inequality.

**Theorem 1.4 (Realizable pairs in the adjacent paragraph for a, b ≥ 2).**

$$\forall a, b \in \mathbb{N}, ((2 \le a) \land (2 \le b)) \Rightarrow ((\exists G \in \operatorname{FiniteSimpleGraphs}, (\operatorname{upColorWeight}\left(G\right) = a) \land (\operatorname{romanNumber}\left(G\right) = b)) \Leftrightarrow (b \le 2 \cdot a))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.graph_pairs_iff` (`✓ std3`). ∎

*Resolves.* `Problems/garrido-2025-up-color-roman-graph-pairs` (proved) by `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.graph_pairs_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"garrido-2025-up-color-roman-graph-pairs","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.graph_pairs_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* María A. Garrido-Vizuete, Mucuy–kak Guevara, Alberto Márquez, Rafael Robles (2025). *Domination on vertex–weighted graphs induced by a coloring*. DOI: [10.48550/arXiv.2502.07248](https://doi.org/10.48550/arXiv.2502.07248). URL: <https://arxiv.org/abs/2502.07248v1>.

*Commentary.*

The standard Roman construction labels an ordinary dominating set by twos and its complement by zeros. An up-color dominating set is an ordinary dominating set and each selected color is at least one. Together these facts bound the Roman minimum by twice the up-color minimum.

Both minima add over disjoint unions. Restricting a witness to each summand preserves feasibility because every edge stays in its summand. Conversely, witnesses on the summands combine and their costs add.

Garrido and coauthors give the minima q and two for a complete graph of order q + 1 with q at least one on p. 11. Its colors are distinct and its largest color is at least q. The maximal-color vertex must be selected, and colors zero through q attain cost q by selecting only that vertex. A Roman labeling of weight below two cannot cover a graph with at least two vertices, and one vertex labeled two covers the clique.

For natural numbers a and b with 2 ≤ a, 2 ≤ b, and b ≤ 2a, the Lean proof combines these components to attain both minima on a single graph. For even b = 2t, the bound gives t ≤ a. Use one clique of order a − t + 2 and t − 1 copies of the two-vertex clique. The component costs sum to a and 2t. For odd b = 2t + 1 the bound gives t ≤ a − 1. Use an even witness for a − 1 and 2t and add one isolated vertex, increasing each minimum by one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.graph_pairs_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.problem_5_6`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.romanNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination.upColorWeight`
