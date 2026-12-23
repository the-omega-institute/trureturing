# Cyclic transport of the Pfaffian

## Abstract

Cyclic transport of the Pfaffian.

**Theorem 1.1 (Cyclic transport of the Pfaffian).**

$$c \le 2 \cdot k \land Symmetric\left(w\right) \to Pf\left(Rotate\left(w, c\right)\right) = Pf\left(w\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PfaffianMatchingOrder.pfaffian_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be a natural half-order, w a symmetric matrix over a commutative ring on Fin (2k), and c a natural cut with c ≤ 2k. Rotate reindexes both matrix coordinates by the inverse cyclic permutation. Rotation preserves the crossing count of each reoriented matching and its unsigned product, so the signed sum is invariant.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PfaffianMatchingOrder.pfaffian_rotate`
- Dependency: [D5/S0/Certificates/Combinatorics/NormalizedPfaffian](../../../S0/Certificates/Combinatorics/NormalizedPfaffian.md)
