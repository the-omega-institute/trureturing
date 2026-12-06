# Finite correlation endpoints in Schmidt's Question 5.86

## Abstract

Finite correlation endpoints for a nonnegative unit lower triangular kernel.

Schmidt, Factorization Theorems and Canonical Representations for Generating Functions of Special Sums, arXiv:2209.12287v1, Section 5.1, Notation 5.85, Equation (1) and Question 5.86, printed pages 79–80 (PDF pages 96–97). Use the fixed kernel D = I + 2 E₂₁ in the printed one-based coordinates.

**Definition 1.1 (The one-entry perturbation).**

Lean statement: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.kernel`

*Formalization.* `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.kernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

For each ring R and a in R, kernel(a) is the matrix on natural row and column indices given by the identity plus the matrix supported at (1, 0) with entry a. The first row and column of this matrix have index zero.

**Definition 1.2 (Leading square blocks).**

Lean statement: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.leading`

*Formalization.* `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.leading` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

For every type R, matrix M on the natural indices with entries in R, and natural N, leading(M, N) restricts both indices to Fin N through the value maps.

**Theorem 1.3 (The two-sided inverse).**

Lean statement: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.leading_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.leading_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

Over every ring and for every N, leading(kernel(2), N) times leading(kernel(-2), N) is the identity in both orders. The single off-diagonal matrix squares to zero when the entry lies in the block. For N at most one both restrictions are identities.

**Theorem 1.4 (The kernel satisfies the triangular domain).**

Lean statement: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.kernel_nonneg_unit_triangular`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.kernel_nonneg_unit_triangular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

Over the integers, every entry of kernel(2) is nonnegative and every diagonal entry is one. At every pair i < j, both kernel(2) and kernel(-2) have entry zero.

**Definition 1.5 (The one-based denominator).**

Lean statement: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.paperDenominator`

*Formalization.* `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.paperDenominator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

For each real formal series C and natural n, put cₖ = [qᵏ]C and write A(n,k) for kernel(-2) at (n - 1, k - 1), using natural subtraction. The denominator is n times the square root of the product of the sum of cₖ² and the sum of A(n,k)², each summed over 1 ≤ k ≤ n. This is defined at n = 0 as well.

**Definition 1.6 (The one-based row).**

Lean statement: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.paperRow`

*Formalization.* `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.paperRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

For each real formal series C and natural n with nonzero paperDenominator(C,n), take the sum of the separate absolute values |cₖ A(n,k)| for 1 ≤ k ≤ n and divide by paperDenominator(C,n).

**Definition 1.7 (Finite values of the printed statistic).**

Lean statement: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.PaperFiniteValue`

*Formalization.* `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.PaperFiniteValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

For every real formal series C and real x, PaperFiniteValue(C,x) holds exactly when there is a proof of nonzero denominator for every positive row and the partial sums of those rows, from row 1 to row N, tend to x as the natural number N tends to infinity. All positive-row denominators are nonzero exactly when c₁ is nonzero. The first row has prefix energy c₁², and every later prefix contains that term. The visualization code gives zero-prefix rows its own convention. The theorem uses the quotient printed in Equation (1).

**Definition 1.8 (The lower endpoint).**

$$L = 1+\frac{1}{2\sqrt{5}}$$

*Formalization.* `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.threshold` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

The real threshold is one plus the reciprocal of twice the square root of five.

**Definition 1.9 (The endpoint condition).**

$$\forall V: \operatorname{Set}\left(\mathbb{R}\right), (\operatorname{Endpoint}\left(V\right) \iff (\forall x: \mathbb{R}, (x \in V \implies x > L)) \land ((\operatorname{IsGLB}\left(V, L\right)) \land ((\operatorname{sInf}\left(V\right) = L) \land ((\forall x: \mathbb{R}, (\exists y: \mathbb{R}, ((y \in V) \land (y > x)))) \land ((\neg \exists x: \mathbb{R}, (\operatorname{IsLeast}\left(V, x\right))) \land (\neg \exists x: \mathbb{R}, (\operatorname{IsGreatest}\left(V, x\right))))))))$$

*Formalization.* `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.Endpoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

For every subset V of the reals, Endpoint(V) means that every member is strictly above the threshold L, L is a greatest lower bound, the real infimum is L, for every real x there is a member y strictly above x, and V has neither a least nor a greatest element.

**Theorem 1.10 (Neither coefficient class attains an extremum).**

$$(\operatorname{Endpoint}\left(\{x: \mathbb{R} \mid \exists C: \operatorname{PowerSeries}\left(\mathbb{Q}\right), ((\operatorname{constantCoeff}\left(C\right) \neq 0) \land (\operatorname{PaperFiniteValue}\left(\operatorname{map}\left(\mathbb{Q}, \mathbb{R}, C\right), x\right)))\}\right)) \land (\operatorname{Endpoint}\left(\{x: \mathbb{R} \mid \exists C: \operatorname{PowerSeries}\left(\mathbb{Z}\right), ((\operatorname{constantCoeff}\left(C\right) = 1) \land (\operatorname{PaperFiniteValue}\left(\operatorname{map}\left(\mathbb{Z}, \mathbb{R}, C\right), x\right)))\}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.question_5_86_original` (`✓ std3`). ∎

*Resolves.* `Problems/schmidt-2022-correlation-extrema-question-5-86` (proved) by `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.question_5_86_original`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"schmidt-2022-correlation-extrema-question-5-86","declaration_gid":"D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.question_5_86_original","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2022). *Factorization Theorems and Canonical Representations for Generating Functions of Special Sums*. DOI: [10.48550/arXiv.2209.12287](https://doi.org/10.48550/arXiv.2209.12287). URL: <https://arxiv.org/abs/2209.12287v1>.

*Commentary.*

The first set comprises real finite values arising from rational formal power series with nonzero constant coefficient. The second uses integer formal power series with constant coefficient one. The maps embed the coefficients in the reals. Both sets satisfy all six endpoint clauses. Writing a = |c₁| and b = |c₂|, the first row contributes one and the second contributes (2a+b)/(2 sqrt(5) sqrt(a²+b²)). The squared difference 3a²+4ab is positive. The integer polynomials 1+q+Tq² have finite values squeezed to L, with error at most 1/(sqrt(5) T) for T > 0. For any admissible polynomial of degree at most N, rows with n > max(N, 2) vanish because the inverse has only its diagonal in those rows. For N ≥ 3, take the polynomials with constant coefficient one and coefficients 2^(k-1) for 1 ≤ k ≤ N. Their rows after N vanish, and each row 3 ≤ n ≤ N contributes at least sqrt(3)/(2n). Harmonic divergence gives unbounded finite values. The Lambert divisor kernel in Section 5.2 is a separate optimization problem.

## References

- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.Endpoint`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.PaperFiniteValue`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.kernel`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.kernel_nonneg_unit_triangular`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.leading`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.leading_inverse`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.paperDenominator`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.paperRow`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.question_5_86_original`
- Truth anchor: `D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.threshold`
