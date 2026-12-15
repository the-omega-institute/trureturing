# Inverse count coefficients

## Abstract

The inverse of the count-law matrix at the first informative length has explicit entries.

**Theorem 1.1 (Signed and absolute inverse entries).**

$$C_{jk}=\frac{[z^{k}]P_{j}}{\operatorname{choose}(n,k)g_{j}}\quad\land\quad(H\quad\Rightarrow\quad\left|C_{jk}\right|=\frac{[z^{k}]Q_{j}}{\operatorname{choose}(n,k)\left|g_{j}\right|})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/BinaryLudersInverseCoefficients.inverse_entries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the signed identity, take n + 1 strictly ordered real nodes. Fix row j and omit its node. Write C for the inverse count matrix, P and Q for the signed and positive products, and gⱼ for the difference product. The factors (1 − λᵢ)z − λᵢ give the signed numerators. Divide the coefficient of zᵏ by n choose k and by the product of differences λⱼ − λᵢ over the omitted-node complement.

Under H, every node is in [0, 1]. Replacing each factor by (1 − λᵢ)z + λᵢ and taking the absolute value of the difference product gives the absolute entries. Homogenizing the signed product and evaluating at (λ, 1 − λ) yields the Lagrange cardinal polynomial after division by the difference product. [Allen and Kirby, §2.2](https://arxiv.org/abs/2005.03251)

If all nodes have distinct fixed relative offsets at scale h and approach one common value, each gap product contributes hⁿ. At the limit the absolute numerators are the coefficients of a single binomial power. They sum to one, including at zero and one. For n ≥ 1, compare a column with a nonzero scaled limit to its neighbor. The products of corresponding entries are nonpositive, including at zero entries, so this contrast has order h⁻ⁿ.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/BinaryLudersInverseCoefficients.inverse_entries`
- Dependency: [D5/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery](BinaryLudersCountRecovery.md)
