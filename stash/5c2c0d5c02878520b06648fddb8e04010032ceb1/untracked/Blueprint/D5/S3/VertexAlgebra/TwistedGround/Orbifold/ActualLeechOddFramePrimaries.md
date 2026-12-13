# Finite Joint Ising Primaries of the Odd Leech Sector

## Abstract

A finite basis of joint Ising primaries generates the actual odd Leech sector under negative modes.

**Theorem 1.1 (Finite grade decomposition).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.exists_oddGrade_sum`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.exists_oddGrade_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Group the finitely supported tensor basis coordinates by physical grade and apply the negative-parity projection, which preserves each grade.

**Definition 1.2 (Words of negative modes).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.negativeAxisWord`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.negativeAxisWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compose the indicated strictly negative Virasoro modes of the signed axes. The empty word acts by the identity.

**Definition 1.3 (Span of descendants).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.negativeAxisWordSpan`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.negativeAxisWordSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the complex span of the images of the given vectors under all such words.

**Theorem 1.4 (Finite primary basis).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.exists_finite_joint_primaries`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.exists_finite_joint_primaries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a finite linearly independent set spanning the sum of the highest subspaces in grades 0 through 45, with physical energy at most 24. Each vector lies in one physical grade, is killed by all positive axis modes, and has simultaneous zero-mode eigenvalues in {0, 1/2, 1/16}. Induction on the grade shows that negative-mode words on these vectors span the whole negative-parity carrier.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.exists_finite_joint_primaries`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.exists_oddGrade_sum`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.negativeAxisWord`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFramePrimaries.negativeAxisWordSpan`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration](ActualLeechOddFrameGeneration.md)
