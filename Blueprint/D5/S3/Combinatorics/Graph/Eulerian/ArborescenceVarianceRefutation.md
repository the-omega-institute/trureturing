# Gilman's joint arborescence variance rate

## Abstract

The variance of the normalized inward-arborescence count fails the proposed joint lower bound.

**Definition 1.1 (Question 3.4, second sentence).**

$$claim \Leftrightarrow \left(\exists c \in \mathbb{R}, C \in \mathbb{R},\; 0 < c \land \left(0 < C \land \left(\exists N \in \mathbb{N},\; \forall n \in \mathbb{N}, m \in \mathbb{N},\; \left(N \le n \land \left(N \le m \land \left(0 < n \land \left(0 < m \land \left(\operatorname{Even}\left(n\right) \land \operatorname{Even}\left(m\right)\right)\right)\right)\right)\right) \Rightarrow \left(\frac{c}{\operatorname{min}\left(m, n\right)} \le \operatorname{V}\left(n, m\right) \land \operatorname{V}\left(n, m\right) \le \frac{C}{\operatorname{min}\left(m, n\right)}\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.claim` (`✓ std3`).

*Citation.* Pico Gilman (2026). *Ratios of Bounds on Arborescences*. DOI: [10.48550/arXiv.2612.00800](https://doi.org/10.48550/arXiv.2612.00800). URL: <https://arxiv.org/abs/2612.00800v1>.

*Commentary.*

Pico Gilman asks “In particular, is the variance Θ(min(m,n)⁻¹)?” The notation on p. 4 permits any relative growth rate. For positive even n and m, V(n,m) is the variance under the uniform law on labeled Eulerian orientations of K_{n,m}. The observable counts spanning in-arborescences at left vertex zero and multiplies by (2/m)^(n−1)(2/n)^(m−1). One threshold N applies to both dimensions. [Question 3.4, p. 14](https://arxiv.org/pdf/2612.00800v1#page=14)

**Theorem 1.2 (The joint rate fails).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/gilman-2026-arborescence-variance` (refuted) by `D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gilman-2026-arborescence-variance","declaration_gid":"D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pico Gilman (2026). *Ratios of Bounds on Arborescences*. DOI: [10.48550/arXiv.2612.00800](https://doi.org/10.48550/arXiv.2612.00800). URL: <https://arxiv.org/abs/2612.00800v1>.

*Commentary.*

Choose positive even m above the common threshold with 2/m < c. There is an even n ≥ m with V(n,m) ≤ 2/m². The proof transfers the uniform graph law to independent balanced rows conditioned on zero column sums. The normalized count agrees with the Gram determinant on matched outcomes. The first sentence of Question 3.4 and the equal-side case remain open.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Eulerian/BipartiteArborescence](BipartiteArborescence.md)
