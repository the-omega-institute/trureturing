# Continuous Narayana rows from finite Jacobi powers

## Abstract

The unshifted Jacobi moments equal Zeng's continuous Narayana row polynomials.

**Definition 1.1 (The explicit row polynomial).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments.zengRow`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments.zengRow` (`✓ std3`).

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For real θ and natural n, zengRow(θ,n) is the polynomial in ℝ[X] given by summing binom(n,k) · (θ + 1)ₙ / ((θ + 1)ₖ · (θ + 1)ₙ₋ₖ) times Xᵏ over k = 0,…,n. The notation (a)ⱼ means the ascending factorial a(a + 1)⋯(a + j − 1), with (a)₀ = 1. The definition uses Lean's real division for every θ. This is the expression in Zeng's equation (3.2), with the paper's t represented by X.

**Theorem 1.2 (The moment identity at tail zero).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments.hankelMoment_eq_zengRow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments.hankelMoment_eq_zengRow` (`✓ std3`). ∎

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every real θ ≥ 0 and natural n, hankelMoment(narayanaTailWeights(θ,0),n) = zengRow(θ,n) in ℝ[X]. The moment is the (0,0) entry of the nth power of the Jacobi matrix on vertices 0,…,⌊n/2⌋ with the original edge weights. Together with the row definition this gives Zeng's equations (3.2) and (3.3).

The proof works with a larger finite truncation and follows each coefficient in row zero of the matrix power. At each height the coefficient recurrence receives one term from the lower column index, two from the diagonal 1 + X, and one from the higher column index. A factorial and rising-factorial expression satisfies this recurrence and its initial values. At height zero it simplifies to the coefficient of the explicit row, including zero outside the degree range.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments.hankelMoment_eq_zengRow`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments.zengRow`
- Dependency: [D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization](MomentFactorization.md)
