# The parity-dependent disk

## Abstract

The exact attainable two-level readout with an arbitrary finite spectator.

**Theorem 1.1 (The finite spectator determines the sharp radius).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitFiniteDisk.reaches_iff_parity_disk`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitFiniteDisk.reaches_iff_parity_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two real two-level factors and a nonempty finite spectator of dimension n. The input is positive semidefinite, and its quadratic form on each three-factor product vector is the product of the three squared norms. In this scaling the diagonal entries are one. Retain the diagonal, multiply each off-diagonal entry by the real coefficient c, and normalize the square by its trace.

On the first two-level factor, the attainable X and Z readings fill precisely the closed disk of radius c²η/(2n+c²η), where η is n minus its remainder modulo two. The output set is the origin for c = 0 and for n = 1.

The two conditional blocks obey the same rectangular skew-purity bound. The squares of the cross entries add to the output denominator and cancel in the Z numerator. The sharp block in one sector and the identity in the other attain the vertical endpoint. Mixing the sharp block with the identity fills the radii. Orthogonal conjugation on the first factor supplies the directions.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitFiniteDisk.reaches_iff_parity_disk`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk](RebitOutputDisk.md)
- Dependency: [D5/S3/Quantum/Foundation/FlatRealCompositionGram](../../Foundation/FlatRealCompositionGram.md)
- Dependency: [D5/S3/Quantum/Foundation/RectangularSkewPurity](../../Foundation/RectangularSkewPurity.md)
