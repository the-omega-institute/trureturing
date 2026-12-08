# The degree-six arm of Diko–Mazák Question 2

## Abstract

A connected simple six-regular graph on 138 vertices has even cycle decomposition index five.

Alex Diko and Ján Mazák ask “Does there exist a simple 4- or 6-regular graph admitting an ecd whose ecd index is at least 4 or 5, respectively?” Their introduction fixes connected graphs. The degree-six arm asks for a connected simple six-regular graph that admits an even cycle decomposition and requires at least five colors. [arXiv v1, §4, Question 2](https://arxiv.org/html/2611.41240v1#Thmconjecture2)

**Theorem 1.1 (Connectivity of the witness).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.graph_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.graph_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Each nonzero vertex has an adjacent parent with a smaller rank in the spanning tree certificate. Induction on that rank gives a walk from zero to every vertex.

**Theorem 1.2 (Six neighbors at every vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.graph_neighborFinset_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.graph_neighborFinset_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The normalized graph edges incident with a vertex correspond bijectively to its neighbors. The degree check counts six such edges at each vertex.

**Theorem 1.3 (Interpreting the finite checks).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.upper_decomposition_of_checks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.upper_decomposition_of_checks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Successful shape checks turn each row into a simple even cyclic word. Exact list permutation and the absence of duplicate graph edges give coverage and edge disjointness. The color check gives vertex disjointness within each color.

**Theorem 1.4 (A five-color even cycle decomposition).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.upperFamily_isDecomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.upperFamily_isDecomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The explicit certificate gives an exact partition into 60 cycles using five colors. Six are lifted base cycles of lengths 6, 18, 16, 14, 12 and 24. Each of the 18 gadgets contributes three further six-cycles.

**Theorem 1.5 (Four colors are impossible).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.no_four_color_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.no_four_color_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Suppose there is an even cycle decomposition with palette Fin 4. The two attachments of each gadget have the same color, and the retained edge has a different color by cut parity and the degree bound in each color. Summing the two colors in the two-dimensional vector space over the field with two elements gives a nonzero label on each base edge. The three labels at each base vertex are distinct, which gives a proper three-edge coloring of the expanded Petersen graph.

**Theorem 1.6 (Exactly the palettes of size at least five).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.has_decomposition_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.has_decomposition_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Any decomposition with at most four colors embeds into a four-color palette. The explicit five-color decomposition embeds into every palette of size at least five.

**Theorem 1.7 (A connected witness of exact index five).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.result` (`✓ std3`). ∎

*Resolves.* `Problems/diko-mazak-2026-question-2-six-regular` (proved) by `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"diko-mazak-2026-question-2-six-regular","declaration_gid":"D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The theorem exhibits an edge set of strictly increasing endpoint pairs and a simple graph on Fin 138 with decidable adjacency. Adjacency is membership of the normalized pair in that edge set. The graph is connected and every vertex has six neighbors. The same edge set admits a five-color even cycle decomposition and excludes every four-color one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.graph_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.graph_neighborFinset_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.has_decomposition_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.no_four_color_decomposition`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.upperFamily_isDecomposition`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.upper_decomposition_of_checks`
- Dependency: [D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity](ColorParity.md)
- Dependency: [D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring](CycleColoring.md)
- Dependency: [D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion](PetersenExpansion.md)
