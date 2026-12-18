# Up-color domination with four necessary colors

## Abstract

A 28-vertex tree has chromatic number two and requires four colors at minimum up-color domination weight eleven.

**Definition 1.1 (Garrido and coauthors' Problem 5.4).**

$$(\operatorname{claim}) \Leftrightarrow (\forall (V: \operatorname{Type}), [\operatorname{Fintype}\left(V\right)] \forall (G: \operatorname{SimpleGraph}\left(V\right)), \exists (c: \operatorname{Coloring}\left(G, \mathbb{N}\right)), (\exists (D: \operatorname{Finset}\left(V\right)), (\operatorname{UpDominates}\left(G, c, D\right)) \land (\forall (f: \operatorname{Coloring}\left(G, \mathbb{N}\right)), \forall (S: \operatorname{Finset}\left(V\right)), (\operatorname{UpDominates}\left(G, f, S\right)) \Rightarrow (\operatorname{weight}\left(G, c, D\right) \leq \operatorname{weight}\left(G, f, S\right)))) \land (\lvert \operatorname{colorsUsed}\left(c\right) \rvert < 2 \cdot \operatorname{chromaticNumber}\left(G\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.claim` (`✓ std3`).

*Citation.* María A. Garrido-Vizuete, Mucuy-kak Guevara, Alberto Márquez, Rafael Robles (2025). *Domination on vertex–weighted graphs induced by a coloring*. DOI: [10.48550/arXiv.2502.07248](https://doi.org/10.48550/arXiv.2502.07248). URL: <https://arxiv.org/abs/2502.07248v1>.

*Commentary.*

The vertex type is finite and the graph is simple and undirected. A coloring is proper and uses nonnegative integer labels. The number of colors is the cardinality of its image.

A set is feasible for a coloring if every selected vertex has positive color and every unselected vertex has an adjacent selected vertex of strictly higher color. The weight is the sum of the labels of the selected vertices. The coloring and both feasibility comparisons use the same graph.

**Theorem 1.2 (The four-color obstruction).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.problem_5_4_false` (`✓ std3`). ∎

*Resolves.* `Problems/garrido-2025-up-color-domination-problem-5-4` (refuted) by `D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.problem_5_4_false`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"garrido-2025-up-color-domination-problem-5-4","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.problem_5_4_false","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* María A. Garrido-Vizuete, Mucuy-kak Guevara, Alberto Márquez, Rafael Robles (2025). *Domination on vertex–weighted graphs induced by a coloring*. DOI: [10.48550/arXiv.2502.07248](https://doi.org/10.48550/arXiv.2502.07248). URL: <https://arxiv.org/abs/2502.07248v1>.

*Commentary.*

Join two centers by an edge. Attach three tips and four private leaves to each center. Attach two private leaves to each tip. This gives a 28-vertex tree. The tree has a proper two-coloring and its center edge forces chromatic number two.

Each center or tip and its private leaves form a block of weight at least one. Omitting a center costs at least four in its block. At total weight at most eleven, the other center and its tips would all have color one, contradicting properness. Giving a center color one forces its four neighboring blocks to cost at least two, which raises the total to at least twelve.

At weight at most eleven both centers are selected and have distinct labels at least two. The resulting lower bound is eleven. Selecting the eight nonleaves with center labels two and three, tip labels one, and leaf labels zero attains it.

Equality fixes the center labels to two and three in either order and the tip labels to one. All leaves lie outside the set. A tip leaf has label zero and each center leaf has a smaller label than its center. Every optimal coloring therefore uses exactly the labels zero, one, two, and three.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.problem_5_4_false`
