# Merca–Schmidt's degenerate Lambert-series inverse

## Abstract

The printed degenerate Lambert-series inverse formula fails at row 58 and column 1.

Remark 2.7, equation (5), and Schmidt's Conjecture 2.26, equation (10), give the same unweighted inverse-entry formula. Each positive input index k contributes the monomial of degree k divided by one minus the monomial of degree 2k+1. The Euler product multiplies this series. [Merca–Schmidt, arXiv:1712.00611v1, pp. 8–9](https://arxiv.org/pdf/1712.00611v1#page=8) · [Schmidt, arXiv:2209.12287v1, printed p. 31](https://arxiv.org/pdf/2209.12287v1#page=48)

**Definition 1.1 (Ordinary partitions).**

$$\operatorname{p}\left(t\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.partitionNumber` (`✓ std3`).

*Citation.* Mircea Merca, Maxie D. Schmidt (2020). *Factorization Theorems for Generalized Lambert Series and Applications*. DOI: [10.1007/s11139-018-0095-7](https://doi.org/10.1007/s11139-018-0095-7). URL: <https://arxiv.org/abs/1712.00611v1>.

*Commentary.*

For nonnegative integer t, p(t) counts all ordinary partitions of t, including the empty partition at t = 0. At strictly negative integers it is zero.

**Definition 1.2 (The leading factorization matrix).**

$$\operatorname{S}\left(n\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.generatingMatrix` (`✓ std3`).

*Citation.* Mircea Merca, Maxie D. Schmidt (2020). *Factorization Theorems for Generalized Lambert Series and Applications*. DOI: [10.1007/s11139-018-0095-7](https://doi.org/10.1007/s11139-018-0095-7). URL: <https://arxiv.org/abs/1712.00611v1>.

*Commentary.*

The generating matrix of size n has integer entries. Its one-based row r and column k give the coefficient at degree r in the Euler product times q^k times the geometric series of step 2k+1. The finite Euler product through factor n and the geometric sum through power n suffice. Lean proves the coefficient is zero if r < k and is independent of the cutoff once it reaches r−k. The diagonal is one. Lean's indices r−1 and k−1 refer to these same entries.

**Definition 1.3 (The subtracted sum).**

$$\operatorname{U}\left(p, n, k\right) = \sum_{i \in \operatorname{Icc}\left(1, n\right)} \operatorname{firstTerm}\left(p, n, k, i\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.firstSum` (`✓ std3`).

*Citation.* Mircea Merca, Maxie D. Schmidt (2020). *Factorization Theorems for Generalized Lambert Series and Applications*. DOI: [10.1007/s11139-018-0095-7](https://doi.org/10.1007/s11139-018-0095-7). URL: <https://arxiv.org/abs/1712.00611v1>.

*Commentary.*

The interval Icc includes both endpoints. For an integer-valued function p, the term at i is p((n−i)/(2i+1)−k) when n is congruent to i modulo 2i+1. All other terms are zero.

**Definition 1.4 (The added double sum).**

$$\operatorname{V}\left(p, n, k\right) = \sum_{m \in \operatorname{Icc}\left(2, n\right)} \sum_{i \in \operatorname{Icc}\left(1, n\right)} \operatorname{secondTerm}\left(p, n, k, m, i\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.secondSum` (`✓ std3`).

*Citation.* Mircea Merca, Maxie D. Schmidt (2020). *Factorization Theorems for Generalized Lambert Series and Applications*. DOI: [10.1007/s11139-018-0095-7](https://doi.org/10.1007/s11139-018-0095-7). URL: <https://arxiv.org/abs/1712.00611v1>.

*Commentary.*

For an integer-valued function p, put a = p(m+1) and b = p(m−1). The term at (m,i) is p((n−ai−b)/(a(2i+1))−k) when n is congruent to ai+b modulo a(2i+1). All other terms are zero. Both quotients in the printed sums are evaluated on their congruence classes, using signed integer arithmetic and the zero extension of p.

**Definition 1.5 (The printed right-hand side).**

$$\operatorname{R}\left(n, k\right) = \operatorname{p}\left(n - k\right) - \operatorname{U}\left(p, n, k\right) + \operatorname{V}\left(p, n, k\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.conjecturedEntry` (`✓ std3`).

*Citation.* Mircea Merca, Maxie D. Schmidt (2020). *Factorization Theorems for Generalized Lambert Series and Applications*. DOI: [10.1007/s11139-018-0095-7](https://doi.org/10.1007/s11139-018-0095-7). URL: <https://arxiv.org/abs/1712.00611v1>.

*Commentary.*

Here p is the ordinary partition number, used in both sums and in p(n−k).

**Definition 1.6 (The original universal assertion).**

$$C \Leftrightarrow \left(\forall n \in \mathbb{N},\; \forall k \in \mathbb{N},\; \left(1 \le k \land k \le n\right) \Rightarrow \operatorname{inverseEntry}\left(n, k\right) = \operatorname{R}\left(n, k\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.conjecture` (`✓ std3`).

*Citation.* Mircea Merca, Maxie D. Schmidt (2020). *Factorization Theorems for Generalized Lambert Series and Applications*. DOI: [10.1007/s11139-018-0095-7](https://doi.org/10.1007/s11139-018-0095-7). URL: <https://arxiv.org/abs/1712.00611v1>.

*Commentary.*

The notation inverseEntry(n,k) denotes the entry in row n and column k of the inverse of the leading n by n matrix for each positive n and 1 ≤ k ≤ n. This equals the entry of the original triangular inverse because leading blocks recover the first n inputs independently of all later inputs.

**Theorem 1.7 (The entry in row 58 and column 1).**

$$\neg C$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mircea Merca, Maxie D. Schmidt (2020). *Factorization Theorems for Generalized Lambert Series and Applications*. DOI: [10.1007/s11139-018-0095-7](https://doi.org/10.1007/s11139-018-0095-7). URL: <https://arxiv.org/abs/1712.00611v1>.

*Commentary.*

Lean verifies that the determinant of the leading block is one. It checks the product of the 58 by 58 forward matrix with the candidate first column against the first coordinate vector, entry by entry. Multiplication by the inverse then identifies the candidate as its actual first column, whose last entry is 613,767.

The partition recurrence removes one occurrence of the largest allowed part. Lean relates the computed table to ordinary partition cardinalities and proves that every partition query in the two sums lies within the checked range or is negative. The resulting counts give 614,154 − 396 + 8 = 613,766.

Merca and Schmidt already list row 58 in their weighted correction. Their earlier theorems supply the divisor-convolution mechanism used in the written proof. That proof also derives the all-entry odd-divisor Möbius formula and evaluates the weighted correction. The Lean result concerns the two printed unweighted assertions. [Written proof and credit](https://github.com/the-omega-institute/trureturing/issues/37525#issuecomment-7310752038) · [Problem dossier](../../../../../Problems/merca-schmidt-degenerate-lambert-inverse.md)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.conjecture`
- Truth anchor: `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.conjecturedEntry`
- Truth anchor: `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.firstSum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.generatingMatrix`
- Truth anchor: `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.partitionNumber`
- Truth anchor: `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.secondSum`
