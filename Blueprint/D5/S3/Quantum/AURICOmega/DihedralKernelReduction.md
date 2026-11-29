# Fixed dihedral probes for overlap and order discrepancy

## Abstract

Which group kernels can be realized at a fixed rotation and reflection?

Let G be any group and K a real kernel on G, normalized on the diagonal, entrywise nonnegative, symmetric, invariant under simultaneous left and right translations, and positive semidefinite on every finite indexed list with real coefficients. For probes g and h write t = K(1,g), d = K(1,h) − K(g,h), and J = 1 − K(gh,hg). The input contrast d is unrestricted.

**Theorem 1.1 (Exact attainable pairs from integer profiles).**

Lean statement: `D5/S3/Quantum/AURICOmega/DihedralKernelReduction.attainable_iff_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/DihedralKernelReduction.attainable_iff_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For groups in Type, a real pair (t,J) is attainable exactly when an integer profile as above has F(1) = t and F(2) = 1−J. The reverse implication uses the zero extension to the infinite dihedral group.

The first sample is the overlap, and one minus the second sample is the order discrepancy. A profile has F(0)=1, is even and nonnegative, and gives a positive semidefinite difference table on every finite indexed list, including repeated points. The path goes through (k,−k) at time 2k and (k+1,−k) at time 2k+1. Differences agree up to interchange and simultaneous inversion, so the pulled-back finite tables are Gram tables. Extending by zero on reflections gives the reverse witness on the infinite dihedral group.

The bilingual draft proposes this application for Quantum Geometry, §25.1.4. [Bilingual application draft](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7245260362)

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/DihedralKernelReduction.attainable_iff_profile`
- Dependency: [D5/S3/Quantum/AURICOmega/CoordinateInterchangeKernel](CoordinateInterchangeKernel.md)
