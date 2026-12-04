# The first two logarithmic moments

## Abstract

Split the normalized integral at exp(-W/2). Above that point the reciprocal logarithm has a quadratic remainder controlled by the second logarithmic moment, whose unweighted integral over (0,1] is 2. The lower part is controlled by exponential bounds.

**Theorem 1.1 (Lower bound on the half-scale exponential).**

$$\forall W \in \mathbb{R}, 38 \leq W \longrightarrow 500000 \leq \exp\left(\frac{W}{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion.exp_half_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound positions the lower integration endpoint below the exponential split.

**Theorem 1.2 (Fourth power against exponential decay).**

$$\forall W \in \mathbb{R}, 38 \leq W \longrightarrow W^{4} \cdot \exp\left(\frac{-W}{2}\right) \leq \frac{1}{50}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion.fourth_mul_exp_neg_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The estimate bounds the lower tail uniformly in W.

**Theorem 1.3 (The first two logarithmic moments).**

$$\forall W \in \mathbb{R}, \forall w \in (\mathbb{R} \to \mathbb{R}), 38 \leq W \land \operatorname{Measurable}\left(w\right) \land (\forall u \in \mathbb{R}, 0 \leq w\left(u\right) \leq 1) \longrightarrow \left|W \cdot \int_{\frac{2}{\exp\left(W\right)}}^{1} \frac{w\left(u\right)}{\log\left(\exp\left(W\right) \cdot u\right)} du - \int_{0}^{1} w\left(u\right) du - \frac{\int_{0}^{1} w\left(u\right) \cdot (-\log\left(u\right)) du}{W}\right| \leq \frac{9}{2 \cdot W^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion.normalizedIntegralExpansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split the normalized integral at exp(-W/2). Above that point the reciprocal logarithm has a quadratic remainder controlled by the second logarithmic moment, whose unweighted integral over (0,1] is 2. The lower part is controlled by exponential bounds.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion.exp_half_lower`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion.fourth_mul_exp_neg_half`
- Truth anchor: `D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion.normalizedIntegralExpansion`
