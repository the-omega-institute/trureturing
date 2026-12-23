# Separated frequencies of the even cascade polynomial

## Abstract

Paired imaginary factors and quantitative frequency bounds for the weighted CTLN cascade.

Use the even polynomial $E_{k}$ over the complex numbers from Proposition 3.1, equation (5), of Liu’s arXiv:2612.00072v2. The scale ratio is 1024 and the amplifier is $M_{k} = 1024^{k - 2}$. With k fixed, $U_{j}$ is the cascade level weight, including the amplified bottom weight at level one. The ratio $s_{j}$ of the coefficients at degrees j and j + 1 before substituting $X^{2}$ is $M_{k}$ at j = 0 and $\frac{j + 1}{j} \cdot U_{j}$ for 1 ≤ j < k. This is Liu’s coefficient ratio indexed from zero. `D5/L/LinearAlgebra/liu2026unbounded`

**Theorem 1.1 (Frequency brackets and paired linear factors).**

$$\begin{aligned}\forall k: \mathbb{N}, 3 \leq k &\longrightarrow \exists \rho, \omega: \operatorname{Fin}\left(k\right) \to \mathbb{R}, \\&(\forall i: \operatorname{Fin}\left(k\right), \frac{3}{4} \cdot s_{i} < \rho_{i} < \frac{5}{4} \cdot s_{i}) \land\\&(\forall i: \operatorname{Fin}\left(k\right), \omega_{i} = \sqrt{\rho_{i}} \land \left(\omega_{i}\right)^{2} = \rho_{i}) \land\\&(\forall i: \operatorname{Fin}\left(k\right), 4 < \omega_{i}) \land\\&(\forall i: \operatorname{Fin}\left(k\right), i + 1 < k \longrightarrow 16 \cdot \omega_{i} < \omega_{i + 1}) \land\\&(\forall i: \operatorname{Fin}\left(k\right), \left(\omega_{i}\right)^{2} \leq 16 \cdot k^{2} \cdot U_{k - 1}) \land E_{k} = \prod_{i \in \operatorname{Fin}\left(k\right)}(X - \mathrm{i} \cdot \omega_{i})(X + \mathrm{i} \cdot \omega_{i})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors.cascadeE_frequency_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Here i ranges over zero-based indices, and the upright imaginary unit in the factors is the complex square root of −1. Consecutive coefficient ratios increase by a factor of at least 768. The separated-polynomial factorization brackets one positive squared frequency per ratio by opposite signs at the two endpoints. Substituting the square of the indeterminate gives the quadratic factors. The strict brackets and the geometric weights give the frequency estimates, and each quadratic splits at the two imaginary roots.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors.cascadeE_frequency_bounds`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascade](CtlnCascade.md)
- Dependency: [D5/S3/Zeros/SeparatedPolynomialRoots](../../Zeros/SeparatedPolynomialRoots.md)
