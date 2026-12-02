# A finite separation for the Brandt–Thomassé sequence conditions

## Abstract

The sixteen-vertex Clebsch graph is maximal triangle-free and satisfies D3 but fails D4.

**Definition 1.1 (The sequence property).**

$$\operatorname{HasD}\left(G, k\right) \iff \forall m:\mathbb{N}, 1 \leq m \leq k \Rightarrow \forall x:(\operatorname{Fin}\left(3 \times m\right) \to V), \exists y:V, m+1 \leq \lvert\{i:\operatorname{Fin}\left(3 \times m\right) \mid \operatorname{Adj}\left(G, y, x\left(i\right)\right)\}\rvert$$

*Formalization.* `D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.HasD` (`✓ std3`).

*Citation.* Tomasz Łuczak, Joanna Polcyn, and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/abs/2406.10745v1>.

*Commentary.*

Definition 1.1 on page 3 quantifies over every sequence of 3m vertices for each positive m at most k. Repeated vertices are allowed. The cardinality counts positions, so each occurrence of a neighbor contributes one.

**Theorem 1.2 (Łuczak–Polcyn–Reiher Conjecture 5.3).**

$$\exists G:\operatorname{SimpleGraph}\left(\operatorname{Fin}\left(16\right)\right), \operatorname{MaximalTriangleFree}\left(G\right) \land \operatorname{HasD}\left(G, 3\right) \land \neg\operatorname{HasD}\left(G, 4\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.luczak_polcyn_reiher_conjecture_5_3` (`✓ std3`). ∎

*Resolves.* `Problems/luczak-polcyn-reiher-conjecture-5-3` (proved) by `D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.luczak_polcyn_reiher_conjecture_5_3`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"luczak-polcyn-reiher-conjecture-5-3","declaration_gid":"D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.luczak_polcyn_reiher_conjecture_5_3","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tomasz Łuczak, Joanna Polcyn, and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/abs/2406.10745v1>.

*Commentary.*

On Fin 16, two vertices are adjacent when their bitwise XOR is one of 1, 2, 4, 8, 15. The graph has degree five. Its integer adjacency matrix A satisfies A² = 3I − 2A + 2J, with I the identity and J the all-ones matrix. Thus adjacent vertices have no common neighbor and distinct nonadjacent vertices have two. The graph is triangle-free, and adding any missing edge creates a triangle on the same vertex set.

For any sequence of length 3m, let a record its vertex multiplicities. The coordinate of Aa at a vertex counts adjacent positions. If each count is at most m, the deficit b = m·1 − Aa is nonnegative, sums to m, and satisfies 3a + 2b + Ab = m·1. For m = 1 and m = 2, all multiplicities would vanish. For m = 3, the deficit is the indicator of three vertices. Each has one neighbor in that induced graph, contradicting the even degree sum.

At m = 4 the sequence is i ↦ i + 4 for i from 0 through 11. The adjacent-position count is three at vertices 0 through 3 and four at vertices 4 through 15. This gives a failure of D4 at the required threshold five.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.HasD`
- Truth anchor: `D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.luczak_polcyn_reiher_conjecture_5_3`
