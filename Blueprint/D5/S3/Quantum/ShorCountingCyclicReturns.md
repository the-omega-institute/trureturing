# Cyclic returns in the Shor counting marginal

## Abstract

Cyclic returns in the Shor counting marginal

**Theorem 1.1 (Fourier coefficients count cyclic returns).**

$$\forall c \in \mathit{Parameters},\; \forall n \in \mathit{Nat},\; \forall t \in \operatorname{Fin}\left(2^{n}\right),\; \operatorname{sum}\left(y, \operatorname{Fin}\left(2^{n}\right), \operatorname{kernel}\left(2^{n}, y, t\right) \cdot \operatorname{normSquared}\left(\operatorname{runQPE}\left(\operatorname{modularOperator}\left(c\right), n, \operatorname{input}\left(c\right), y\right)\right)\right) = \frac{\left(2^{n} - \operatorname{val}\left(t\right)\right) \cdot \operatorname{indicator}\left(\operatorname{divides}\left(\operatorname{period}\left(c\right), \operatorname{val}\left(t\right)\right)\right) + \operatorname{val}\left(t\right) \cdot \operatorname{indicator}\left(\operatorname{divides}\left(\operatorname{period}\left(c\right), 2^{n} - \operatorname{val}\left(t\right)\right)\right)}{2^{n}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/ShorCountingCyclicReturns.counting_marginal_fourier_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each lag, the Fourier moment counts the fraction of input indices whose work coordinates agree after a cyclic shift. Split the count into shifts that stay within the control interval and shifts that wrap through zero. The two groups have sizes Q minus the lag and the lag. The orbit labels agree in the first group when the period divides the lag and in the second group when it divides Q minus the lag.

**Theorem 1.2 (The zero-outcome probability and its bias).**

$$\forall c \in \mathit{Parameters},\; \forall n \in \mathit{Nat},\; \operatorname{period}\left(c\right) \cdot \left(2^{n}\right)^{2} \cdot \operatorname{normSquared}\left(\operatorname{runQPE}\left(\operatorname{modularOperator}\left(c\right), n, \operatorname{input}\left(c\right), 0\right)\right) = \left(2^{n}\right)^{2} + \operatorname{mod}\left(2^{n}, \operatorname{period}\left(c\right)\right) \cdot \left(\operatorname{period}\left(c\right) - \operatorname{mod}\left(2^{n}, \operatorname{period}\left(c\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/ShorCountingCyclicReturns.counting_zero_bias` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At outcome zero, add the amplitudes belonging to the same orbit label before taking a squared norm. The resulting collision count is the sum of the squared sizes of the residue classes. Dividing Q by the order gives the common part of their sizes and a remainder that counts the larger classes.

**Theorem 1.3 (The uniform-residue value detects divisibility).**

$$\forall c \in \mathit{Parameters},\; \forall n \in \mathit{Nat},\; \operatorname{normSquared}\left(\operatorname{runQPE}\left(\operatorname{modularOperator}\left(c\right), n, \operatorname{input}\left(c\right), 0\right)\right) = \frac{1}{\operatorname{period}\left(c\right)} \Leftrightarrow \operatorname{divides}\left(\operatorname{period}\left(c\right), 2^{n}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/ShorCountingCyclicReturns.counting_zero_eq_inverse_order_iff_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bias vanishes exactly when the remainder is zero. In that case, the order divides the control dimension and the outcome-zero probability is one over the order.

## References

- Truth anchor: `D5/S3/Quantum/ShorCountingCyclicReturns.counting_marginal_fourier_coefficient`
- Truth anchor: `D5/S3/Quantum/ShorCountingCyclicReturns.counting_zero_bias`
- Truth anchor: `D5/S3/Quantum/ShorCountingCyclicReturns.counting_zero_eq_inverse_order_iff_dvd`
- Dependency: [D5/S3/Quantum/ShorCountingMarginal](ShorCountingMarginal.md)
