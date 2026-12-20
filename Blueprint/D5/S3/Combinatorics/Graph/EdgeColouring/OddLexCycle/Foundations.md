# Total coloring and bipartite edge coloring

## Abstract

Native simple graph colorings express the three total-coloring conditions and supply a base edge coloring.

**Definition 1.1 (Lexicographic product).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.lex`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.lex` (`✓ std3`).

*Citation.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

The vertices are pairs. A base edge makes the two fibers completely adjacent. Within one fiber adjacency comes from the second factor. This is Definition 1.3.

**Definition 1.2 (Proper total coloring).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.Total`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.Total` (`✓ std3`).

*Citation.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

The vertex and line-graph colorings separate adjacent vertices and distinct edges with a common endpoint. The incidence field separates a vertex from each incident edge.

**Definition 1.3 (The color set at a vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.colors`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.colors` (`✓ std3`).

*Citation.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

The range collects the vertex color and every color on an incident unordered edge.

**Definition 1.4 (Adjacent-vertex-distinguishing total colorability).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.AVDColorable`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.AVDColorable` (`✓ std3`).

*Citation.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

For a natural palette size q, some proper total coloring with colors in Fin q must have unequal color sets at the ends of every edge.

**Theorem 1.5 (Proper edge coloring of the base).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.bipartite_lineGraph_colorable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.bipartite_lineGraph_colorable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amitayu Banerjee, Jayabalan Geetha, Kanagasabapathi Somasundaram (2026). *Adjacent vertex distinguishing total coloring of certain classes of lexicographic and Indu–Bala products*. DOI: [10.48550/arXiv.2612.24520](https://doi.org/10.48550/arXiv.2612.24520). URL: <https://arxiv.org/abs/2612.24520v1>.

*Commentary.*

For a finite bipartite simple graph G, the line graph is colorable with Δ(G) colors, including zero when the base is edgeless. This is the upper bound in Kőnig’s line coloring theorem, cited as Lemma 2.5.

For positive d = Δ(G), orient the edges by the bipartition and form the zero-one adjacency matrix. If the total is s, adjoin d − (s mod d) dummy edges on disjoint new rows and columns as an identity block. Each line sum stays at most d and the new total is divisible by d. The projected matchings recover multiplicity one on every original edge cell. Their indices give a proper line-graph coloring.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.AVDColorable`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.Total`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.bipartite_lineGraph_colorable`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.colors`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.lex`
- Dependency: [D5/S3/Combinatorics/Graph/ModularEdgeColoring/RegularMatchings](../../ModularEdgeColoring/RegularMatchings.md)
