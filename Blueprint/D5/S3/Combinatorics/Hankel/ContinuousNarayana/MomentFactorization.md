# Finite Jacobi moments and Hankel contraction

## Abstract

Weighted Jacobi powers and exact Cauchy–Binet contraction for Narayana Hankel minors.

**Definition 1.1 (Continuous Narayana edge weight).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.narayanaRho`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.narayanaRho` (`✓ std3`).

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

At original edge index h = 1 the weight is 2/(1 + θ). For h ≥ 2 it is h(h + 2θ − 1)/((h + θ − 1)(h + θ)), with h cast to a real. These are Zeng's weights in equation (3.3). The definition also accepts h = 0, which the Jacobi matrices never access as an edge.

**Definition 1.2 (Jacobi tail weights).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.narayanaTailWeights`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.narayanaTailWeights` (`✓ std3`).

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

At positive edge index h the tail starting at vertex r uses b(h) = ρ(θ,r + h). Its first edge has original index r + 1, as in equation (3.5).

**Definition 1.3 (Jacobi matrix on Fin n).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For any real sequence b, the matrix on vertices 0,…,n − 1 has diagonal 1 + X, upper entry 1, and lower entry X·C(b(h)) at row h and column h − 1. All other entries vanish. The map C embeds a real as a constant polynomial.

**Definition 1.4 (Weight along the edges to a height).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The height weight W(h) is the product of X·C(b(a)) over 1 ≤ a ≤ h.

**Theorem 1.5 (Height weight at zero).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every b, W(0) = 1.

**Theorem 1.6 (Adding an edge to the product).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every h, W(h + 1) = W(h)·X·C(b(h + 1)).

**Theorem 1.7 (Scalar and degree of a height weight).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_eq_C_mul_X_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_eq_C_mul_X_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every h, W(h) = C(∏_{1 ≤ a ≤ h} b(a))·X^h. A zero edge weight can make the resulting monomial zero.

**Theorem 1.8 (Bound on upward displacement).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_apply_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_apply_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every natural p and i,j in Fin n with i + p < j, the (i,j) entry of the pth matrix power is zero.

**Theorem 1.9 (Truncation of a power entry).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_castLE`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_castLE` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For n ≤ N and i,j in Fin n, the (i,j) entry of the pth power is the same in sizes n and N when i + j + p < 2n. A walk from i to j through a vertex at height at least n requires at least 2n − i − j steps.

**Definition 1.10 (Moment from a finite power).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMoment`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMoment` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The pth moment is the (0,0) entry of the pth power on vertices 0,…,⌊p/2⌋. Every walk from zero back to zero in p steps stays within those vertices.

**Theorem 1.11 (The moment in a larger truncation).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_zero_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_zero_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

If ⌊p/2⌋ ≤ N, the (0,0) entry of the pth power on vertices 0,…,N equals the pth moment.

**Theorem 1.12 (Weighted transpose of a Jacobi power).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_mul_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_mul_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

With Δ the diagonal of the height weights on Fin n, J_n^p·Δ = Δ·(J_n^p)ᵀ for all n,p and arbitrary b. The one-step identity follows from the height weight recurrence, so the proof needs no division even when an edge weight is zero.

**Theorem 1.13 (Reverse an output entry).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_to_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_to_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every j in Fin (n + 1), (J_{n+1}^p)[j,0] = W(j)·(J_{n+1}^p)[0,j].

**Definition 1.14 (Finite output matrix).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.outputMatrix`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.outputMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

On the common index range 0,…,n, O_n[i,h] = (J_{n+1}^i)[0,h].

**Definition 1.15 (Finite Hankel matrix).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMatrix`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

On the same range the entry H_n[i,j] is the moment of order i + j.

**Theorem 1.16 (Hankel matrix factorization).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMatrix_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMatrix_factorization` (`✓ std3`). ∎

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For all b and n, H_n = O_n·Δ·O_nᵀ. The common truncation contains all vertices needed for moments of order i + j ≤ 2n. The factorization is the finite form of Zeng's Proposition 2.4, equation (2.8).

**Theorem 1.17 (Contraction over common heights).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMinor_cauchyBinet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMinor_cauchyBinet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For any injective row and column tuples R,C from Fin k into Fin (n + 1), sum over k-element height sets K in {0,…,n}. Each summand is (∏_{h∈K} W(h))·det O_n[R,K]·det O_n[C,K]. Use the given order of R and C and increasing order on K in both determinants. Applying cauchyBinet from CompoundMatrices proves that the sum equals the Hankel minor, as in equation (4.3) for increasing endpoints.

**Theorem 1.18 (A height above all selected rows).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.outputMinor_eq_zero_of_above`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.outputMinor_eq_zero_of_above` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For maps R,K from Fin k into Fin (n + 1), if K(a) exceeds every R(i) for some a in Fin k, column a of the selected output matrix vanishes and its determinant is zero.

**Theorem 1.19 (Bounded common height sets).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMinor_cauchyBinet_of_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMinor_cauchyBinet_of_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For injective endpoint tuples in any order, if every selected row is at most u and every selected column is at most v, restrict the contraction to k-element subsets of {0,…,n} whose heights are all at most min(u,v).

**Theorem 1.20 (Degree in the height contraction).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.coeff_hankelMinor_cauchyBinet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.coeff_hankelMinor_cauchyBinet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For the unrestricted contraction and any natural degree d, put s = ∑_{h∈K} h for each height set K. If s ≤ d, multiply the scalar product ∏_{h∈K}∏_{a=1}^h b(a) by the degree-(d − s) coefficient of det O_n[R,K]·det O_n[C,K]. If s > d, that summand is zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.coeff_hankelMinor_cauchyBinet`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMatrix`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMatrix_factorization`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMinor_cauchyBinet`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMinor_cauchyBinet_of_bounds`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.hankelMoment`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_eq_C_mul_X_pow`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_succ`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.heightWeight_zero`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_apply_eq_zero`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_castLE`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_mul_weights`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_to_zero`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.jacobiMatrix_pow_zero_zero`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.narayanaRho`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.narayanaTailWeights`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.outputMatrix`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization.outputMinor_eq_zero_of_above`
- Dependency: [D5/S3/Quantum/Schatten/CompoundMatrices](../../../Quantum/Schatten/CompoundMatrices.md)
