# Ordinary zero forcing for subcubic complements

## Abstract

The ordinary white counts fail log-concavity at order 35. A component test gives a sufficient condition at rank three.

**Definition 1.1 (Coefficients by white-set size).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.whiteCoefficient`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.whiteCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

The coefficient at rank j counts sets of j initially white vertices whose complementary blue set forces the graph. A zero-forcing derivation uses the original inductive color-change rule.

**Theorem 1.2 (Only white ranks two and three can fail).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

For a subcubic complement, a strict log-concavity failure at rank i plus one requires i equal to one or two. At rank one, successful pairs use only vertices whose singleton succeeds, so the number of pairs is bounded by the square of the singleton count. At ranks at least four, the next coefficient vanishes because a first force would require at least four complement neighbors.

**Theorem 1.3 (The rank-two inequality for ordinary zero forcing).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.rank_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.rank_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

On every finite simple graph, the square of the successful pair count is at least the product of the singleton and triple counts. A successful triple has no twin pair. For each successful singleton and triple, at least two vertices of the triple can be paired with the singleton. Each resulting choice determines two successful pairs and marks one endpoint of the first pair. The original triple and choice can be recovered from this data.

**Theorem 1.4 (Only white rank three can fail in a subcubic complement).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_rank_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_rank_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Combining the rank-two inequality with the existing exclusions leaves white rank three as the only possible strict failure for a subcubic complement.

**Theorem 1.5 (A strict failure needs at least five vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_order_ge_five`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_order_ge_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

A strict failure requires a successful four-set. Its first force uses a source outside that four-set.

**Definition 1.6 (Coefficient contribution of one complement component).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.componentCount`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.componentCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

At white rank k, count successful sets containing at least k minus one vertices in the specified component of the complement.

**Theorem 1.7 (A componentwise bound at white rank three).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.component_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.component_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

Let H be a finite simple graph with decidable adjacency, let n be its order, and count ordinary forcing in its complement. If the square of the rank-three contribution of each component of H is at least n choose 2 times its rank-four contribution, then the square of the total rank-three count is at least the product of the rank-two and rank-four counts. A first force leaves all its other white vertices adjacent to its source in H. At ranks three and four, this determines a unique component containing all but at most one white vertex. Summing over components and using the pair count bound gives the inequality.

**Theorem 1.8 (A strict failure at order 35).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.order35_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.order35_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anirudh Kishore (2026). *Zero-forcing polynomials of complements of subcubic graphs and of graphs built by unions and joins*. DOI: [10.48550/arXiv.2612.21558](https://doi.org/10.48550/arXiv.2612.21558). URL: <https://arxiv.org/html/2612.21558v1>.

*Commentary.*

There exists a simple graph H on Fin 35 with decidable adjacency and every H-degree at most three. In the complement of H, the ordinary white counts at ranks zero through four are 1, 35, 585, 190, and 62. Every rank at least five has count zero. The square of 190 is strictly less than 585 times 62. The concrete checker input witness consists of the four-cycle 01230 with pendant edges 04 and 15, nine disjoint paths on three vertices, and a single edge. The reusable enumeration reverses the first force from each successful white set, following Kishore's first-force observation in §2. The proof verifies the degree bound and computes the five counts using the soundness equality coefficient_eq_families. SubcubicComponentCounts.order35_minimum_of_component_bound uses this strict failure for the existence half of the minimum asked for after Kishore's Proposition 5.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.componentCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.component_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_order_ge_five`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_rank`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.failure_rank_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.order35_exists`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.rank_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity.whiteCoefficient`
- Dependency: [D5/S3/Combinatorics/GeneralizedPetersen/ZeroForcingThree](../../GeneralizedPetersen/ZeroForcingThree.md)
