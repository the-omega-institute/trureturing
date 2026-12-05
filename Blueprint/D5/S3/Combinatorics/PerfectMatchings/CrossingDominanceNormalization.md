# Crossing dominance and endpoint normalization

## Abstract

Crossing dominance and endpoint normalization.

**Theorem 1.1 (Crossing dominance and endpoint normalization).**

$$CrossingDominant\left(w\right), p < q \to 0 \le PaddedDifference\left(B\left(w\right), p, q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/CrossingDominanceNormalization.paddedMixedDifference_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weight w is on Fin (m+2) and satisfies crossing dominance, which includes positivity and symmetry and bounds the crossing product by both the adjacent and the nested products. For p < q in Fin m, the endpoint-normalized interior B(w) has nonnegative padded mixed differences, including at the first row and last column.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/CrossingDominanceNormalization.paddedMixedDifference_nonneg`
