# Sharp Bessel indicator increment factor

## Abstract

The sharp Bessel increment factor is attained at the first positive index.

**Definition 1.1 (DeSalvo’s Open Problem 8.1).**

Lean statement: `D5/S3/Analytic/Bessel/SharpSteinIncrement.claim`

*Formalization.* `D5/S3/Analytic/Bessel/SharpSteinIncrement.claim` (`✓ std3`).

*Citation.* Stephen DeSalvo (2026). *Two moments suffice for Bessel approximation: conditioned differences, contingency tables, and probabilistic divide-and-conquer*. DOI: [10.48550/arXiv.2611.00263](https://doi.org/10.48550/arXiv.2611.00263). URL: <https://arxiv.org/abs/2611.00263v2>.

*Commentary.*

Prove the observed $\operatorname{sup}_{j}[G(j+1)/\nu+F(j-1)/(j(j+k))]=(1+o(1))/\nu$ with the explicit analogue of $(1-e^{-\lambda})$, sharpening the constant $3$ in $\Lambda_{k,\nu}$.

Let k be a nonnegative integer and ν a positive real. Normalize the weights νⁱ/(i!(i+k)!) by their sum over i ≥ 0 to obtain pᵢ. For j ≥ 1, the strict prefix below j is the source’s F(j−1) and the tail starting at j+1 is G(j+1). The centered solution at n+1 divides the prefix sum of indicator masses minus the corresponding prefix mass times the whole indicator mass by νpₙ.

At each j ≥ 1 the greatest absolute increment over indicators of subsets of the natural numbers equals G(j+1)/ν + F(j−1)/(j(j+k)). This value is at most (1−p₀)/ν, with equality exactly at j=1. Over all indicators and positive indices the greatest absolute increment is (1−p₀)/ν. The mass p₀ is at most (k+1)/(k+1+ν), and for each fixed k the product of ν and the greatest increment tends to one as ν tends to infinity.

**Theorem 1.2 (Exact factor and unique maximizing index).**

Lean statement: `D5/S3/Analytic/Bessel/SharpSteinIncrement.result`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Bessel/SharpSteinIncrement.result` (`✓ std3`). ∎

*Resolves.* `Problems/desalvo-sharp-bessel-increment` (proved) by `D5/S3/Analytic/Bessel/SharpSteinIncrement.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"desalvo-sharp-bessel-increment","declaration_gid":"D5/S3/Analytic/Bessel/SharpSteinIncrement.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Stephen DeSalvo (2026). *Two moments suffice for Bessel approximation: conditioned differences, contingency tables, and probabilistic divide-and-conquer*. DOI: [10.48550/arXiv.2611.00263](https://doi.org/10.48550/arXiv.2611.00263). URL: <https://arxiv.org/abs/2611.00263v2>.

*Commentary.*

Dividing the normalized Bessel series terms by k! yields the weights, whose sum is finite. Every mass is positive. Detailed balance relates successive masses by dⱼ₊₁pⱼ₊₁ = νpⱼ, where dⱼ = j(j+k). Comparing the resulting ratios term by term gives the two tail-ratio inequalities. In the centered increment the coefficients on indicator mass below and above j are nonpositive, and the coefficient on indicator mass at j is nonnegative. Their sum against the whole mass is zero, and the singleton at j attains the positive bound.

Detailed balance cancels the changing terms in adjacent values of the envelope. The decrement is F(j−1)(1/dⱼ−1/dⱼ₊₁), which is strictly positive since the prefix contains p₀ and the death rates strictly increase. The first balance and total mass one give both the value at j=1 and the stated upper bound on p₀.

## References

- Truth anchor: `D5/S3/Analytic/Bessel/SharpSteinIncrement.claim`
- Truth anchor: `D5/S3/Analytic/Bessel/SharpSteinIncrement.result`
- Dependency: [D5/S3/Analytic/BesselRedheffer/Series](../BesselRedheffer/Series.md)
