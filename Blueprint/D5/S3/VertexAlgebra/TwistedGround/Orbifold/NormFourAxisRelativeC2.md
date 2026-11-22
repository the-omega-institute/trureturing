# Relative C2 for a Norm-Four Axis

## Abstract

Actual fixed-source products in the relative C2 subspace of one norm-four axis.

Work with lattice data D and a proof that det(D.G) is a unit. Let S be the vacuum descendant space of the axis with charge a and complex parameter s. Each state of S is included in the fixed lattice sector. Write ρ(u,n) for the integer mode n of the actual fixed-source field on the negative twisted parity sector.

**Definition 1.1 (Relative subspace of the odd twisted sector).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.relativeC2`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.relativeC2` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the complex span of ρ(u,−2)m over u in S and arbitrary odd twisted states m.

**Theorem 1.2 (All axis-source products at index at most minus two).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.higher_mode_mem`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.higher_mode_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume B(a,a) = 4 and s² = 1. Translation preserves S. The derivative identity for ρ(Tu,n) expresses ρ(u,n−1) using the nonzero scalar −n when n ≤ −2. Induction puts all these products in the relative subspace. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldTranslation.vm_translation`.

**Theorem 1.3 (The minus-one mode of a vacuum C2 generator).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.minus_two_iterate_mem`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.minus_two_iterate_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under B(a,a) = 4 and s² = 1, the minus-one mode of the actual fixed product u_(−2)v sends every odd twisted state into relative C2. The fixed-source Borcherds iterate has outer indices −2−i and −3−i for i ≥ 0. Every term therefore lies in the relative subspace. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldField.fixedParitySlice_borcherds`.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.higher_mode_mem`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.minus_two_iterate_mem`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.relativeC2`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldField.fixedParitySlice_borcherds`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldTranslation.vm_translation`
- Dependency: [D5/S3/VertexAlgebra/Lattice/NormFourVacuumC2Algebra](../../Lattice/NormFourVacuumC2Algebra.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldTranslation](OriginalOrbifoldTranslation.md)
