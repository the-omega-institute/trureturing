# Parity in a real two-by-n flat product state

## Abstract

Odd-dimensional real skew blocks reduce the sharp purity of a flat product state.

**Theorem 1.1 (Sharp real two-by-n purity).**

Lean statement: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Match the real product statistics of the uniform state on a two-level and an n-level system. The maximum purity is the inverse of n minus the parity of n divided by twice n squared. Conditioning on the two basis levels gives two unit diagonal blocks after scaling. The remaining real skew block is a contraction. Odd dimension forces one zero singular value. Disjoint planar skew rotations attain the bound.

**Theorem 1.2 (Purity reaches the cap at minimum rank).**

Lean statement: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_eq_iff_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_eq_iff_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The flat statistics force trace one. The rank is at least n plus the parity of n, and the state has this rank exactly when it attains the purity cap.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_eq_iff_rank`
- Truth anchor: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_sharp`
