# The eight-adjacency join excess

## Abstract

The sharp cubic coefficient of the eight-adjacency join excess.

**Definition 1.1 (Graphs eligible at a natural budget).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.excessValuesEight`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.excessValuesEight` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Include every finite positive-order simple graph with base eight-adjacency dimension at most the budget and a feasible eight-adjacency generator of its one-vertex join. Disconnected graphs are included. Both dimensions are finite on this class. The excess is the join dimension minus the base dimension.

**Definition 1.2 (The extremal excess).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.E8`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.E8` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Take the real supremum of the excess values at the given budget.

**Theorem 1.3 (Finite upper bound).**

$$402 \leq s \implies E_{8}(s) \leq \frac{s^{3}}{120} + \frac{7}{2}s^{2} + 7s + 8$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.E8_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The repair counts each six-point deficiency by its twenty unordered triples. The remaining repairs contribute at most a quadratic term.

**Theorem 1.4 (Finite lower bound at fixed projective line size).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.E8_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.E8_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For each positive integer d put r equal to five to the power d plus one. At every natural budget s of at least 67 times r, the excess is at least one over 120 minus one over 40r, times the cube of s, minus 2010r over 40 times the square of s. Use r groups of size 67 times one plus a multiple of 30, taking the largest such size that fits the budget. Each group splits into full copies of the 67-point graph. The transversal blocks meet each copy at most once. Every block contributes a forced vertex, so the count is the number of master blocks times the cube of the group size.

**Theorem 1.5 (Exact cubic coefficient).**

$$\lim_{s \in \mathbb{N}, s \to \infty} \frac{E_{8}(s)}{s^{3}} = \frac{1}{120}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.tendsto_E8_div_cube` (`✓ std3`). ∎

*Resolves.* `Problems/khan-hayat-haidar-2026-eight-adjacency-leading-constant` (proved) by `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.tendsto_E8_div_cube`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khan-hayat-haidar-2026-eight-adjacency-leading-constant","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.tendsto_E8_div_cube","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Fix a projective line large enough for the desired accuracy in the leading coefficient. At that size the normalized quadratic errors tend to zero through the natural budgets. The resulting coefficient answers the authors' section 9 question at multiplicity eight.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.E8`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.E8_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.E8_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.excessValuesEight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.tendsto_E8_div_cube`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/EightAdjacency/BlockGraph](BlockGraph.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ProjectiveDesign](ProjectiveDesign.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/EightAdjacency/QuadraticBlocks](QuadraticBlocks.md)
