# Rational orthonormal marked orbit

## Abstract

All marked points are rational orthonormal vectors on one finite skew orbit.

**Definition 1.1 (Cast a rational square matrix to the reals).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realMatrix`

*Formalization.* `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Apply the canonical rational-to-real ring homomorphism to each matrix entry before taking the exponential.

**Definition 1.2 (Cast a rational vector to the reals).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realVector`

*Formalization.* `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Cast each rational coordinate to the corresponding real coordinate.

**Theorem 1.3 (The real cast preserves dot products).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realVector_dot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realVector_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

The dot product of two cast vectors equals the real cast of their rational dot product because the ring homomorphism preserves the finite sum of coordinate products.

**Definition 1.4 (Eight orbit coordinates per supported frequency).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.OrbitIndex`

*Formalization.* `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.OrbitIndex` (`✓ std3`).

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Index the orbit by a coordinate in the eight-dimensional skew block, formed from two copies of the four quaternion coordinates, and a frequency from the support of the cosine weights.

**Theorem 1.5 (The orthonormal frame has identity Gram matrix).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.rationalFrameGram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.rationalFrameGram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Place the rational vectors in the columns of a matrix U. Each entry of UᵀU is the dot product of its indexed columns, so the orthonormality hypothesis gives UᵀU = I.

**Theorem 1.6 (Rational orbit with exact phase-one times).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.songRationalOrbit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.songRationalOrbit` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

This is the phase-one part of Song’s Lemma 5.4. Use the skew quaternion blocks of Lemma 5.3, with a positive rational squared scale d, and the matrix exponential formula (5.4). A four-square representation of each nonnegative rational coefficient gives a rational starting vector of the prescribed squared block norm. The same four-square theorem produces the entries of the rational skew block.

Cast to real matrices for the exponential. At a marked angle divided by √d, each block has rational coefficients by the harmonic identities. The resulting orbit inner products equal the cosine polynomial at differences, so the marked frame is orthonormal. Measured from its zero-class vector, the modulus-one inner products occur precisely at the marked classes after normalization by 2π/√d and have value +1.

**Theorem 1.7 (The real-to-complex cast commutes with the matrix exponential).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.mapMatrix_real_exp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.mapMatrix_real_exp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

The entrywise real-to-complex map is a continuous ring homomorphism on square matrices. It carries the real matrix exponential to the complex exponential of the cast matrix.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.OrbitIndex`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.mapMatrix_real_exp`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.rationalFrameGram`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realMatrix`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realVector`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.realVector_dot`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit.songRationalOrbit`
- Dependency: [D5/S3/Quantum/Dynamics/SongRealization/CosineWeights](CosineWeights.md)
- Dependency: [D5/S3/Quantum/Entanglement/Marginals/RationalQubitMixedEndpoint](../../Entanglement/Marginals/RationalQubitMixedEndpoint.md)
