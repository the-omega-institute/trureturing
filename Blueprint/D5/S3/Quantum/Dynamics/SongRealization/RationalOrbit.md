# Rational orthonormal marked orbit

## Abstract

All marked points are rational orthonormal vectors on one finite skew orbit.

**Theorem 1.1 (Rational orbit with exact phase-one times).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.songRationalOrbit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.songRationalOrbit` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

This is the phase-one part of Song’s Lemma 5.4. Use the skew quaternion blocks of Lemma 5.3, with a positive rational squared scale d, and the matrix exponential formula (5.4). A four-square representation of each nonnegative rational coefficient gives a rational starting vector of the prescribed squared block norm. The same four-square theorem produces the entries of the rational skew block.

Cast to real matrices for the exponential. At a marked angle divided by √d, each block has rational coefficients by the harmonic identities. The resulting orbit inner products equal the cosine polynomial at differences, so the marked frame is orthonormal. Measured from its zero-class vector, the modulus-one inner products occur precisely at the marked classes after normalization by 2π/√d and have value +1.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.songRationalOrbit`
- Dependency: [D5/S3/Quantum/Dynamics/SongRealization/CosineWeights](CosineWeights.md)
- Dependency: [D5/S3/Quantum/Entanglement/Marginals/RationalQubitMixedEndpoint](../../Entanglement/Marginals/RationalQubitMixedEndpoint.md)
