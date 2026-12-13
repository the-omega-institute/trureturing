# The Odd Leech Grades and the Ising Frame

## Abstract

Lower-grade generation in the negative-parity Leech twisted sector.

The action is that of the 48 signed axes of the actual Leech frame. The norm-four state formula has the Dong–Mason–Zhu attribution recorded by Shimakura, arXiv:1202.6107, equation (1.3). The grade indexed by N has unshifted tensor energy 3/2 + N/2.

**Theorem 1.1 (Axis signs).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.sign_sq`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.sign_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both signs used to label the axes have square one.

**Theorem 1.2 (Commutation across distinct axes).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_commute`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The commuting modes of distinct signed axes restrict to commuting endomorphisms on the negative-parity carrier.

**Theorem 1.3 (Sum of the zero modes).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.odd_zero_sum`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.odd_zero_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of the axis zero modes is the physical tensor energy operator on the negative-parity carrier.

**Definition 1.4 (Physical grade).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddGrade`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddGrade` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The physical tensor grade is pulled back along the inclusion of the negative-parity carrier.

**Theorem 1.5 (Energy criterion for the grade).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.mem_oddGrade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.mem_oddGrade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in grade N is equivalent to having tensor energy 3/2 + N/2.

**Theorem 1.6 (Grade of a nonnegative mode image).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_lower`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A mode of index n sends grade N into grade N − 2n when 2n is at most N.

**Theorem 1.7 (Vanishing below grade zero).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_lower_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_lower_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When 2n exceeds N the tensor basis has no vector at the resulting energy, so the mode of index n annihilates the grade.

**Definition 1.8 (Lower-grade mode images).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.descendantGrade`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.descendantGrade` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each signed axis and positive integer n with 2n at most N, take the image of grade N − 2n under its Virasoro mode L(−n), and sum these subspaces.

**Definition 1.9 (Highest vectors).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highestGrade`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highestGrade` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Intersect the physical grade with the kernels of all strictly positive axis modes.

**Definition 1.10 (Inner product on the odd carrier).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddInnerCore`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddInnerCore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the positive tensor Hermitian form to the negative-parity subspace.

**Theorem 1.11 (Adjoint of a signed-axis mode).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_adjoint`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_adjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the restricted tensor inner product, the adjoint of the mode of index n is the mode of index −n.

**Theorem 1.12 (Grade decomposition).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.grade_split`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.grade_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tensor Hermitian adjoints identify the highest subspace with the orthogonal complement of the lower-grade images inside the grade. The two subspaces sum to the grade and have zero intersection.

**Definition 1.13 (Joint highest eigenspace).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.jointHighestGrade`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.jointHighestGrade` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Within the highest subspace, prescribe the zero-mode eigenvalue of every signed axis.

**Theorem 1.14 (Joint eigenvector decomposition).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highestGrade_eq_iSup_joint`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highestGrade_eq_iSup_joint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The commuting symmetric zero modes preserve the finite-dimensional highest subspace. Their joint eigenspaces span it.

**Theorem 1.15 (Allowed weights).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highest_weight`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highest_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonzero highest eigenvector the Ising null relation and the Virasoro commutator at indices 1 and −1 restrict each eigenvalue to 0, 1/2, or 1/16.

**Theorem 1.16 (Bound on primary energy).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.jointHighestGrade_eq_bot`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.jointHighestGrade_eq_bot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The energy of a nonzero joint highest vector is the sum of its 48 weights. Each is at most 1/2, so joint highest spaces vanish in grades N greater than 45.

**Theorem 1.17 (Generation above energy 24).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.grade_eq_descendantGrade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.grade_eq_descendantGrade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When N exceeds 45 the highest summand vanishes. The images of strictly lower grades under negative axis modes then span the entire grade.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.descendantGrade`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.grade_eq_descendantGrade`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.grade_split`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highestGrade`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highestGrade_eq_iSup_joint`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.highest_weight`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.jointHighestGrade`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.jointHighestGrade_eq_bot`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.mem_oddGrade`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddGrade`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddInnerCore`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_adjoint`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_commute`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_lower`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.oddMode_lower_eq_zero`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.odd_zero_sum`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration.sign_sq`
- Dependency: [D5/S3/VertexAlgebra/HalfFock/NormFourAxisAdjoint](../../HalfFock/NormFourAxisAdjoint.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame](../../Lattice/LeechFrame/ActualLeechIsingFrame.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingEnergy](FixedSourceIsingEnergy.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight](FixedSourceIsingHighestWeight.md)
