# Sharp purity for two real three-level systems

## Abstract

The largest purity of a real three-level pair with flat product statistics.

**Theorem 1.1 (The greatest trace of the square is twenty-one in trace-nine normalization).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/QutritSharpPurity.sharp_flat_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/QutritSharpPurity.sharp_flat_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale a trace-one density on two real three-level systems by nine. Flatness means that its quadratic form on each real product vector is the product of the two squared norms. The largest trace of the square of this scaled matrix is 21. The corresponding density has purity 7/27.

The flat product tests force three identity diagonal blocks and skew off-diagonal blocks. Positivity on a pair of block rows makes its skew block a contraction. In dimension three such a block acts by a cross product, with squared Frobenius norm at most two. The Gram matrix of the dot and cross products attains the bound by the norm identity. The attaining state has rank four. Its row Gram certificate is diagonal with entries 3, 2, 2 and 2 at trace nine.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/QutritSharpPurity.sharp_flat_purity`
- Dependency: [D5/S3/Quantum/Foundation/RealProductBlockPurity](../../Foundation/RealProductBlockPurity.md)
