# The rank filtration of the square-zero edge quotient

## Abstract

Rank subquotients of the square-zero edge algebra and multiplication of their classes.

**Definition 1.1 (The exact-rank monomial coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/RankFiltration.rankGradeBasis`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/RankFiltration.rankGradeBasis` (`✓ std3`).

*Citation.* Iwao Mizukai (2026). *The Negami Polynomial and Broken-Circuit Stanley–Reisner Rings*. DOI: [10.48550/arXiv.2609.05936](https://doi.org/10.48550/arXiv.2609.05936). URL: <https://arxiv.org/abs/2609.05936v2>.

*Commentary.*

The polynomial quotient has squarefree edge monomials as a basis. The rank-d quotient divides the subspace supported in ranks at most d by the subspace supported in ranks below d. Its coordinates are indexed by the subsets of rank d, as in Definition 9.1 of arXiv v2.

**Theorem 1.2 (Multiplication in the rank subquotients).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/RankFiltration.rankGradeToQuotient_mul_monomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/RankFiltration.rankGradeToQuotient_mul_monomial` (`✓ std3`). ∎

*Citation.* Iwao Mizukai (2026). *The Negami Polynomial and Broken-Circuit Stanley–Reisner Rings*. DOI: [10.48550/arXiv.2609.05936](https://doi.org/10.48550/arXiv.2609.05936). URL: <https://arxiv.org/abs/2609.05936v2>.

*Commentary.*

Rank subadditivity gives multiplication at the sum of the rank bounds. A lower-rank representative in either input gives a lower-rank product, so multiplication descends to the subquotients. As in Lemma 9.2, a monomial class product survives exactly for disjoint subsets whose union has rank equal to the sum of the bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/RankFiltration.rankGradeBasis`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/RankFiltration.rankGradeToQuotient_mul_monomial`
