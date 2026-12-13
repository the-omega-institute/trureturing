# Irreducible Cyclic Representations of the Odd Leech Sector

## Abstract

The actual odd Leech twisted sector is a finite internal direct sum of irreducible cyclic representations for the modes of the signed Ising frame.

**Definition 1.1 (Cyclic span).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicSpan`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the complex span of all negative-axis words on one seed, including the empty word.

**Theorem 1.2 (Stability under all axis modes).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.oddMode_mem_cyclicSpan`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.oddMode_mem_cyclicSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a joint highest seed, commute each mode past the first letter of a negative word. Modes on distinct axes commute, and the same-axis Virasoro commutator reduces to a mode on the shorter word and a scalar term.

**Definition 1.3 (Restricted axis modes).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicMode`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicMode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict each signed-axis mode to the stable cyclic span.

**Theorem 1.4 (Highest vectors in a cyclic span).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.highest_mem_seedLine`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.highest_mem_seedLine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tensor Hermitian adjoints make a highest vector orthogonal to every nonempty negative word. Subtract its component along the seed to obtain a vector orthogonal to the entire cyclic span, which vanishes by positivity.

**Theorem 1.5 (Irreducibility).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclic_irreducible`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclic_irreducible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An invariant nonzero subspace contains a nonzero vector of lowest physical grade. Positive modes annihilate this vector, so the subspace contains the seed line. Invariance under negative modes gives the entire cyclic span.

**Theorem 1.6 (Orthogonal cyclic spans).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicSpans_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicSpans_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For orthogonal highest seeds with the second seed a joint zero-mode eigenvector, move negative modes across the Hermitian form as positive modes. Stability of the second cyclic span reduces every pairing to the orthogonal seed case.

**Theorem 1.7 (Finite internal direct sum).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.exists_finite_primary_cyclic_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.exists_finite_primary_cyclic_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the finite basis of joint primaries in grades 0 through 45. The corresponding cyclic spans generate the carrier. If a summand met the sum of the others nontrivially, irreducibility would put its seed in that sum. The highest vectors in that sum lie in the span of its seeds, contradicting linear independence.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicMode`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicSpan`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclicSpans_orthogonal`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.cyclic_irreducible`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.exists_finite_primary_cyclic_decomposition`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.highest_mem_seedLine`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameCyclic.oddMode_mem_cyclicSpan`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries](ActualLeechOddFramePrimaries.md)
