# Factorization of a corrected base power

## Abstract

Under positive evaluation at two, the signed factor is allocated to one side and the base power is split between the two sides.

**Theorem 1.1 (Factorization of a corrected base power).**

$$\begin{aligned}\forall n: \mathbb{N}, 0 < n \Rightarrow \forall k: \mathbb{N}, \forall p: \mathbb{Z}[Y], \forall q: \mathbb{Z}[Y], 0 < \operatorname{eval}(p, 2) \Rightarrow 0 < \operatorname{eval}(q, 2) \Rightarrow p \cdot q = \operatorname{linearBase}(n)^{k} \cdot linearFactor \Rightarrow\\\exists a \le k, ((p = \operatorname{linearBase}(n)^{a} \cdot linearFactor \land q = \operatorname{linearBase}(n)^{k - a}) \lor (q = \operatorname{linearBase}(n)^{a} \cdot linearFactor \land p = \operatorname{linearBase}(n)^{k - a}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/Prime.positive_factors_of_linearBase_power_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the coordinate Y, linearBase(n) is nY + n² + 1 and linearFactor is Y − 1. Primality allocates the linear factor and the base factors. Positive evaluations fix the unit sign.

## References

- Truth anchor: `D5/S3/Factorization/VegaCoso/Prime.positive_factors_of_linearBase_power_mul`
- Dependency: [D5/S3/Factorization/VegaCoso/Symmetric](Symmetric.md)
