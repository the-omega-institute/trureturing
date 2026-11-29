# Virasoro modes on grade three at central charge 48

## Abstract

Virasoro modes on grade three at central charge 48

Let F be a complex state-field vertex algebra with a grading G. Negative grades vanish, and the jth mode of a state of grade h takes grade d into grade h+d−j−1. The lower-grade data give the vacuum line in grade zero, the conformal line in grade two, and a symmetric complex bilinear form B whose values on the two generators paired with themselves are 1 and 24, respectively.

**Definition 1.1 (Virasoro commutator).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.VirasoroRelations`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.VirasoroRelations` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write L_m for mode m+1 of the conformal state. For every pair of integer indices m and n and every state, L_m L_n is L_n L_m plus (m−n)L_(m+n) and a scalar term. That term is 4(m³−m) times the state if m+n=0 and zero otherwise.

**Theorem 1.2 (Third mode of the vacuum descendant).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mode_three_descendant`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mode_three_descendant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the Virasoro commutator at central charge 48, L₃L₋₃1 = 96·1. The commutator at indices 3 and −3 gives this scalar because L₃ and L₀ kill the vacuum.

**Theorem 1.3 (Second Virasoro mode of the conformal state).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mode_two_conformal`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mode_two_conformal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the central-charge-48 Virasoro relations, L₂ applied to the conformal state gives 24 times the vacuum. Use the commutator at indices 2 and −2 on the vacuum.

**Definition 1.4 (Vacuum coordinate kernel).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.primary`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.primary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The submodule P₃ of grade three is the kernel of the linear functional x ↦ B(1,L₃x)/96.

**Theorem 1.5 (Joint kernel of positive Virasoro modes).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mem_primary_iff`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mem_primary_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the Virasoro commutator, the lower-grade data, and that grade one vanishes. A state in grade three belongs to P₃ exactly when L_m kills it for every positive integer m. The vacuum pairing detects L₃ because its image is in the vacuum line. On grade three, L₂ and all L_m with m > 3 vanish by the grading. For x in P₃, the commutator then gives L₂L₁x = L₃x = 0. Since L₁x lies in the conformal line and L₂ sends its generator to 24 times the vacuum, L₁x = 0.

**Definition 1.6 (Kernel and vacuum descendant coordinates).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.split`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.split` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Under the Virasoro commutator and the lower-grade data, the complex linear equivalence from P₃ × ℂ onto grade three sends (p,a) to p+aL₋₃1. The vacuum coordinate takes value 1 on L₋₃1 since L₃L₋₃1=96·1. The inverse reads the vacuum coordinate and subtracts that multiple of L₋₃1. When grade one vanishes, P₃ is the joint kernel of the positive Virasoro modes on grade three.

**Theorem 1.7 (Dimension from the character).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.finrank_primary`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.finrank_primary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the Virasoro commutator, the lower-grade data, vanishing grade one, and finite-dimensional nonnegative grades. Assume a weight-24 modular form for the full modular group has period-one expansion equal to the square of the shifted discriminant expansion times the series of actual grade dimensions. The lower-grade dimensions are 1, 0, and 1. The character theorem gives dimension 42,987,520 in grade three. The linear equivalence then gives dimension 42,987,519 for P₃.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.VirasoroRelations`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.finrank_primary`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mem_primary_iff`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mode_three_descendant`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.mode_two_conformal`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.primary`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.split`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48Character](C48Character.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/C48VacuumWard](C48VacuumWard.md)
