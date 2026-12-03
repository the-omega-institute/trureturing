# Exact arithmetic bounds for double stars

## Abstract

The two attained arithmetic bounds for a double star coincide for all positive leaf counts.

**Definition 1.1 (Rounded lower term).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall h \in \mathbb{N},\; \operatorname{lowerTerm}\left(a, b, h\right)=h (2 \operatorname{ceilDiv}\left(a+b, h\right)-1+\operatorname{ceilDiv}\left(a, h\right)+\operatorname{ceilDiv}\left(b, h\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.lowerTerm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Minimum Abelian Cayley Hosts: Complete Multipartite Graphs, Double Stars, and a Lower Bound for the Tree Problem of Babai and Sós*. DOI: [10.48550/arXiv.2611.38607](https://doi.org/10.48550/arXiv.2611.38607). URL: <https://arxiv.org/abs/2611.38607v1>.

*Commentary.*

For a positive denominator, ceilDiv is the ceiling of the rational quotient. Lean's natural-number ceiling division assigns zero at denominator zero. All subtraction in these formulas is natural-number subtraction.

**Definition 1.2 (Upper term for one enlargement).**

$$\forall A \in \mathbb{N},\; \forall B \in \mathbb{N},\; \operatorname{upperTerm}\left(A, B\right)=\min\left(3(A+B)-\gcd\left(A, B\right), 5 \max\left(A, B\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.upperTerm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Minimum Abelian Cayley Hosts: Complete Multipartite Graphs, Double Stars, and a Lower Bound for the Tree Problem of Babai and Sós*. DOI: [10.48550/arXiv.2611.38607](https://doi.org/10.48550/arXiv.2611.38607). URL: <https://arxiv.org/abs/2611.38607v1>.

*Commentary.*

The two branches use the greatest common divisor and the larger leaf count, respectively.

**Definition 1.3 (Minimum over denominators).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \operatorname{lowerMin}\left(a, b\right)=\operatorname{inf}_{1\le h<a+b} \operatorname{lowerTerm}\left(a, b, h\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.lowerMin` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Minimum Abelian Cayley Hosts: Complete Multipartite Graphs, Double Stars, and a Lower Bound for the Tree Problem of Babai and Sós*. DOI: [10.48550/arXiv.2611.38607](https://doi.org/10.48550/arXiv.2611.38607). URL: <https://arxiv.org/abs/2611.38607v1>.

*Commentary.*

The infimum is taken in the natural numbers. For positive leaf counts the index set contains one and is finite, so this is the attained minimum in Theorem 6.4.

**Definition 1.4 (Minimum over enlargements).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \operatorname{upperMin}\left(a, b\right)=\operatorname{inf}_{a\le A, b\le B} \operatorname{upperTerm}\left(A, B\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.upperMin` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Minimum Abelian Cayley Hosts: Complete Multipartite Graphs, Double Stars, and a Lower Bound for the Tree Problem of Babai and Sós*. DOI: [10.48550/arXiv.2611.38607](https://doi.org/10.48550/arXiv.2611.38607). URL: <https://arxiv.org/abs/2611.38607v1>.

*Commentary.*

The coordinatewise enlargement set includes the original pair. Its values are natural numbers, so it has a least attained value even though the index set is unbounded.

**Theorem 1.5 (Equality of the attained minima).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; 0<a \Rightarrow 0<b \Rightarrow \operatorname{lowerMin}\left(a, b\right)=\operatorname{upperMin}\left(a, b\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.result` (`✓ std3`). ∎

*Resolves.* `Problems/fokam-souop-bitjoka-2026-double-star-problem-1` (proved) by `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fokam-souop-bitjoka-2026-double-star-problem-1","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Minimum Abelian Cayley Hosts: Complete Multipartite Graphs, Double Stars, and a Lower Bound for the Tree Problem of Babai and Sós*. DOI: [10.48550/arXiv.2611.38607](https://doi.org/10.48550/arXiv.2611.38607). URL: <https://arxiv.org/abs/2611.38607v1>.

*Commentary.*

Each positivity assumption is necessary. For leaf counts (0, 2) or (2, 0), the only allowed denominator is one, giving lower minimum 5. The upper minimum is 4, attained at the same pair. Every enlargement has gcd at most its coordinate sum, and its larger coordinate is at least two, so its construction value is at least 4.

At denominator one the lower term is three times the total leaf count minus one. At any denominator at least the total leaf count, all three ceilings are one and the term is three times the denominator. Thus the lower minimum bounds the term at every positive denominator.

For each enlargement, use its greatest common divisor as denominator to bound the lower minimum by the first upper term. Use the maximum as denominator for the second upper term. At that denominator the individual ceilings are one and the ceiling of the sum is at most two.

At a minimizing denominator, the ceiling of the sum equals either the sum of the individual ceilings or one less. The latter would make the lower term at least three times the total leaf count, contradicting the trial at denominator one. Round the two counts up to multiples of the minimizing denominator. Their greatest common divisor is at least that denominator, which bounds the upper minimum by the lower minimum.

Theorems 6.1 and 6.4 of the paper, together with induced-subgraph monotonicity as used in Theorem 6.8, place the minimum abelian Cayley host order between these two values. Through those published graph bounds, the arithmetic identity gives the exact host order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.lowerMin`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.lowerTerm`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.upperMin`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic.upperTerm`
