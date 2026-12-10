# Sharp purity for five-by-five real norm-composition compressions

## Abstract

Sharp real five-by-five purity under a square eight-dimensional extension.

**Theorem 1.1 (The greatest purity is 89/625).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression.sharp_compression_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression.sharp_compression_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a real bilinear multiplication with both input spaces and the output space Euclidean of dimension eight. The squared norm of each product must equal the product of the two input squared norms. Restrict each input to a five-dimensional subspace. Form the Gram matrix of the products of the two orthonormal input bases and divide by 25. The largest trace of the square of this normalized Gram matrix is 89/625.

Each full input slice at a basis vector is an orthogonal map. Sum the slice identities to relate the five-by-five row Gram to the row Gram of the two orthogonal complements. The latter has trace nine and trace of the square at most 21. The relation adds 68 to its trace of the square. The signed octonion multiplication attains equality when both input subspaces use the first five basis vectors.

**Theorem 1.2 (A fixed product branch produces a singlet at optimal probability 4/25).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression.optimal_singlet_herald`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression.optimal_singlet_herald` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complexify the normalized five-by-five octonion compression and take one local success contraction on each factor. Among pairs whose product success output is proportional to the two-qubit singlet, the greatest joint success probability is 4/25.

Two fixed local isometries attain it. The complement identity under partial transpose bounds the complex product readout at one singlet diagonal entry, which yields the upper bound.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression.optimal_singlet_herald`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression.sharp_compression_purity`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/QutritSharpPurity](QutritSharpPurity.md)
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose](../../Entanglement/AbsolutePPT/RealProductFlatTranspose.md)
- Dependency: [D5/S3/VertexAlgebra/MonsterTwistedOctonionNorm](../../../VertexAlgebra/MonsterTwistedOctonionNorm.md)
