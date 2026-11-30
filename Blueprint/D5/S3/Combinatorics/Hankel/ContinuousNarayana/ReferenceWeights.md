# Reference weights and coefficients for Jacobi tails

## Abstract

Explicit leading reference coefficients and edge dominance control the interval defect expansion.

**Definition 1.1 (Jacobi edge weights).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho` (`✓ std3`).

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

With parameter θ, edge h joins h − 1 and h. The weight is 2/(1 + θ) at h = 1 and h(h + 2θ − 1)/((h + θ − 1)(h + θ)) otherwise, with h cast to a real for this expression. The formula defines a value at natural index zero, which the Jacobi matrices never access as an edge.

**Definition 1.2 (Tail weights).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho` (`✓ std3`).

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The weight at edge h of the tail starting at vertex r is ρ(θ,r + h). Thus its first edge has original index r + 1.

**Definition 1.3 (Reference edge sequence).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The reference weight at h is ρ(θ,h) for θ < 1 and one for θ ≥ 1.

**Theorem 1.4 (First edge at parameter zero).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_zero_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_zero_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

At θ = 0 the first edge has weight 2.

**Theorem 1.5 (Later edges at parameter zero).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_zero_add_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_zero_add_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

At θ = 0 all edges h = n + 2 for natural n have weight one.

**Theorem 1.6 (One rational expression for positive parameter).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_succ_of_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_succ_of_pos` (`✓ std3`). ∎

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ > 0 and natural n, ρ(θ,n + 1) = (n + 1)(n + 2θ)/((θ + n)(θ + n + 1)), including n = 0.

**Theorem 1.7 (Positive actual edge weights).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

If θ ≥ 0 and h > 0 then ρ(θ,h) > 0.

**Theorem 1.8 (Antitonicity up to parameter one).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_antitone_of_le_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_antitone_of_le_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For 0 ≤ θ ≤ 1 the sequence n ↦ ρ(θ,n + 1) is nonincreasing on the naturals, including at both parameter endpoints.

**Theorem 1.9 (Upper bound above parameter one).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_le_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_le_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 1 and h > 0 the actual weight ρ(θ,h) is at most one.

**Theorem 1.10 (Positive tail edge weights).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0, any natural shift r and any h > 0, tailRho(θ,r,h) > 0.

**Theorem 1.11 (Antitonicity of the reference).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho_antitone`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho_antitone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 the sequence n ↦ referenceRho(θ,n + 1) is nonincreasing on the naturals.

**Theorem 1.12 (Reference dominance at the same index).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_le_referenceRho`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_le_referenceRho` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0, every shift r and every h > 0, tailRho(θ,r,h) ≤ referenceRho(θ,h).

**Theorem 1.13 (Reference dominance on a suffix).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_le_referenceRho_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_le_referenceRho_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 and naturals r,u,h with u < h, tailRho(θ,r,h) ≤ referenceRho(θ,h − u). The positive reference index h − u is measured from the suffix start u.

**Theorem 1.14 (Sign of the scalar defect).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho_sub_tailRho_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho_sub_tailRho_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 and u < h the defect referenceRho(θ,h − u) − tailRho(θ,r,h) is nonnegative for every natural r.

**Definition 1.15 (Explicit reference coefficient table).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Write e(n,d) for referenceCoeff at fixed θ. It is zero for d > n. For d ≤ n and θ = 0 it is one at d = 0 or d = n and zero elsewhere, including a single one when n = d = 0. Write rise(θ,j) for the rising factorial θ(θ + 1)⋯(θ + j − 1), with rise(θ,0) = 1, and put A(j) = rise(θ,j)/j!. For d ≤ n and θ < 1 with θ ≠ 0, the definition gives A(d)·A(n − d)/A(n). For d ≤ n and θ ≥ 1 it gives one.

**Theorem 1.16 (Coefficients outside the degree range).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_of_gt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_of_gt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every real parameter and d > n the table has e(n,d) = 0.

**Theorem 1.17 (Endpoint coefficients at parameter zero).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_at_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_at_zero` (`✓ std3`). ∎

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

At θ = 0, e(n,d) is one exactly when d = 0 or d = n and is zero otherwise. At n = 0 this gives the polynomial 1.

**Theorem 1.18 (Unit coefficients from parameter one onward).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_of_one_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_of_one_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 1, e(n,d) is one if d ≤ n and zero otherwise.

**Theorem 1.19 (Binomial and rising factorial formula).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_eq_choose`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_eq_choose` (`✓ std3`). ∎

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For 0 < θ < 1 and d ≤ n, e(n,d) = binom(n,d)·rise(θ,d)·rise(θ,n − d)/rise(θ,n). This is the coefficient of the Gegenbauer expression in Zeng's Lemma 3.1.

**Theorem 1.20 (Nonnegative coefficients in every degree).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 and all natural n,d the table entry e(n,d) is nonnegative.

**Theorem 1.21 (Constant coefficient).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_const`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_const` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 and every natural n, e(n,0) = 1.

**Theorem 1.22 (Degree-n coefficient).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_top`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 and every natural n, e(n,n) = 1.

**Definition 1.23 (Polynomial from the coefficient table).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The polynomial P(n) is the sum of e(n,d)·X^d over 0 ≤ d ≤ n. At θ = 0 it is 1 for n = 0 and 1 + X^n for n > 0. At θ ≥ 1 it is the sum of X^d over 0 ≤ d ≤ n.

**Theorem 1.24 (Coefficient extraction at every degree).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.coeff_referencePolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.coeff_referencePolynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every real θ and all natural n,d, the degree-d coefficient of P(n) equals e(n,d).

**Theorem 1.25 (Reference polynomial of length zero).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0, P(0) = 1.

**Theorem 1.26 (Reference polynomial of length one).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0, P(1) = 1 + X.

**Theorem 1.27 (Continuant recurrence in all reference regimes).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_add_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_add_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 and every natural n, P(n + 2) = (1 + X)·P(n + 1) − X·C(referenceRho(θ,n + 1))·P(n). Here C embeds a real scalar as a constant polynomial.

**Theorem 1.28 (Uniqueness of the reference polynomials).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.eq_referencePolynomial_of_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.eq_referencePolynomial_of_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0, any sequence of real polynomials with initial values 1 and 1 + X that satisfies the reference continuant recurrence at every n equals P at every n.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.coeff_referencePolynomial`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.eq_referencePolynomial_of_recurrence`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_at_zero`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_const`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_eq_choose`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_of_gt`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_of_one_le`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceCoeff_top`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_add_two`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_one`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referencePolynomial_zero`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho_antitone`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.referenceRho_sub_tailRho_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_antitone_of_le_one`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_le_one`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_pos`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_succ_of_pos`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_zero_add_two`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.rho_zero_one`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_le_referenceRho`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_le_referenceRho_sub`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights.tailRho_pos`
