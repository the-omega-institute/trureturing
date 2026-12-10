# Parity in a real two-by-n flat product state

## Abstract

Odd-dimensional real skew blocks reduce the sharp purity of a flat product state.

**Theorem 1.1 (Exact normalized product fiber).**

Lean statement: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_iff_unique_skew_contraction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_iff_unique_skew_contraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty n-level factor, scale the state by 2n. Its two diagonal blocks are identity matrices. The upper-right block determines the unique real skew contraction K, and the lower-left block is its transpose. Conversely, each such block matrix gives a normalized state with the uniform real product statistics. Schur elimination gives rank n plus the rank of the positive defect I − KᵀK.

**Theorem 1.2 (Sharp real two-by-n purity).**

Lean statement: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Match the real product statistics of the uniform state on a two-level and an n-level system. The maximum purity is the inverse of n minus the parity of n divided by twice n squared. Conditioning on the two basis levels gives two unit diagonal blocks after scaling. The remaining real skew block is a contraction. Odd dimension forces one zero singular value. Disjoint planar skew rotations attain the bound.

**Theorem 1.3 (Purity reaches the cap at minimum rank).**

Lean statement: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_eq_iff_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_eq_iff_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The flat statistics force trace one. The defect has rank zero at equality in even dimension. In odd dimension it has an eigenvalue one and its trace is one exactly when its rank is one. This gives equality in the purity bound precisely at rank n plus the parity of n.

**Theorem 1.4 (The least rank is attained).**

Lean statement: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_rank_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_rank_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every flat normalized state has rank at least n plus the parity of n. The planar rotation construction attains the sharp purity and therefore also attains that least rank.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_iff_unique_skew_contraction`
- Truth anchor: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_eq_iff_rank`
- Truth anchor: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_purity_sharp`
- Truth anchor: `D5/S3/Quantum/Foundation/RectangularSkewPurity.normalized_flat2_rank_minimum`
- Dependency: [D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds](../../LinearAlgebra/Matrix/RealSkewSpectralBounds.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/CycleGramSupport](../Information/GramGeometry/CycleGramSupport.md)
