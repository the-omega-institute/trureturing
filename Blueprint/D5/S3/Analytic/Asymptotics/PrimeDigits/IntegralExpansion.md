# The first two logarithmic moments

## Abstract

Split the normalized integral at exp(-W/2). Above that point the reciprocal logarithm has a quadratic remainder controlled by the second logarithmic moment, whose unweighted integral over (0,1] is 2. The lower part is controlled by exponential bounds.

**Theorem 1.1 (The first two logarithmic moments).**

$$\forall W \in \mathbb{R}, \forall w \in \mathbb{R} \to \mathbb{R}, 38 \leq W \land \operatorname{Measurable}\left(w\right) \land \forall u \in \mathbb{R}, 0 \leq w\left(u\right) \leq 1 \longrightarrow \left|W \cdot \int_{\frac{2}{\exp\left(W\right)}}^{1} \frac{w\left(u\right)}{\log(\exp\left(W\right) \cdot u)} du - \int_{0}^{1} w\left(u\right) du - \frac{\int_{0}^{1} w\left(u\right) \cdot (-\log(u)) du}{W}\right| \leq \frac{9}{2 \cdot W^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion.normalizedIntegralExpansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split the normalized integral at exp(-W/2). Above that point the reciprocal logarithm has a quadratic remainder controlled by the second logarithmic moment, whose unweighted integral over (0,1] is 2. The lower part is controlled by exponential bounds.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion.normalizedIntegralExpansion`
