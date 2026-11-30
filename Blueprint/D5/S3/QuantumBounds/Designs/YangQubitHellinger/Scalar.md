# A pointwise fourth-order Hellinger estimate

## Abstract

Bound finite squared Hellinger distance using four weighted moments.

**Theorem 1.1 (Square-root differences for two nonnegative masses).**

$$\forall A \in \mathbb{R},\; \forall B \in \mathbb{R},\; 0 \le A + B \Rightarrow \left(0 \le A - B \Rightarrow \left(A \le 2 \Rightarrow B^{2} \cdot \left(1 - \left(A - 1\right) + \frac{\left(A - 1\right)^{2}}{2}\right) + \frac{B^{4}}{32} \le \left(\operatorname{sqrt}\left(A + B\right) - \operatorname{sqrt}\left(A - B\right)\right)^{2}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Scalar.pointwise_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If A is zero then B is zero. For positive A the squared difference is 2A times one minus the square root of 1 minus B squared over A squared. The square-root estimate follows by factoring its remainder as (1 minus s) cubed times (s plus 3) divided by 4, with s the square root. This remains valid when one of the two masses vanishes.

With v equal to A minus 1, the reciprocal estimate follows by multiplying by 1 plus v and factoring the remainder as v squared times (1 minus v) divided by 2. The cap A at most 2 gives 4A cubed at most 32. For nonnegative weights, homogeneity of the square root permits summation. Substitution of the second, third and two fourth moments gives the polynomial bound, which dominates the linear bound on the closed unit interval.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Scalar.pointwise_lower`
- Dependency: [D5/S3/TotalVariation/Hellinger](../../../TotalVariation/Hellinger.md)
