# The six-adjacency join excess

## Abstract

The sharp quadratic leading coefficient of the six-adjacency join excess.

**Definition 1.1 (The extremal excess at a natural budget).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.E6`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.E6` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Take the real supremum of the excess over finite simple graphs of positive order with base six-adjacency dimension at most the budget and a feasible six-adjacency generator of the join. Disconnected graphs are included. Both dimensions are attained natural numbers on this class, and the excess is their nonnegative difference. The class is nonempty for every budget at least nine.

**Theorem 1.2 (Finite upper bound).**

$$\forall s \in \mathbb{N}, 9 \leq s \implies E_{6}(s) \leq \frac{s^{2}}{12} + 10s + 6$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.E6_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The repair counts each four-element outside set by its six unordered pairs. The repairs for the other deficient vertices cost at most a linear term.

**Theorem 1.3 (Finite lower bound at fixed depth).**

$$\forall d \in \mathbb{N}, \forall s \in \mathbb{N}, 9 \leq s \implies (\frac{1}{12} - \frac{1}{12 \cdot 4^{d}})s^{2} - (6 + 2d)s \leq E_{6}(s)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.E6_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Use nine times the integer part of the budget divided by nine as the number of old points. At depth d, the recursive packing covers all but a bounded fraction of the pairs and a linear error. Remove blocks that repeat a copy. For each retained block, the tight apex pair forces its block vertex into every join generator. The retained block count gives the excess lower bound.

**Theorem 1.4 (Exact quadratic coefficient).**

$$\lim_{s \in \mathbb{N}, s \to \infty} \frac{E_{6}(s)}{s^{2}} = \frac{1}{12}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.tendsto_E6_div_sq` (`✓ std3`). ∎

*Resolves.* `Problems/khan-hayat-haidar-2026-six-adjacency-leading-constant` (proved) by `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.tendsto_E6_div_sq`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khan-hayat-haidar-2026-six-adjacency-leading-constant","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.tendsto_E6_div_sq","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For any positive error, fix the packing depth so that its deficit in the quadratic coefficient is smaller than half the error. For that depth, division by the square of the budget makes the linear errors in the finite lower and upper bounds tend to zero. This gives the leading constant at multiplicity six in the authors' section 9 question.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.E6`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.E6_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.E6_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.tendsto_E6_div_sq`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/GraphPacking](GraphPacking.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound](UpperBound.md)
