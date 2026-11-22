# Joint Generation for the Actual Leech Ising Frame

## Abstract

Finite joint highest-weight generation of the actual odd Leech sector.

In the actual rank-24 Leech lattice, take the 24 orthogonal norm-four charges of `D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechNormFourFrame.charge` and both signs of the axis state from `D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame.axis`. The index p lies in (Fin 12 × Bool) × Bool, with its final Boolean choosing the sign.

**Definition 1.1 (Actual odd Leech sector).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.OddSector`

*Formalization.* `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.OddSector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the negative parity submodule of the actual Leech twisted tensor carrier.

**Definition 1.2 (Odd frame modes).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode`

*Formalization.* `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the charge and sign at p, the mode L(p,n) is coefficient n + 1 of the actual fixed source on the odd sector.

**Definition 1.3 (Unshifted energy grade).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddGrade`

*Formalization.* `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddGrade` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the eigenspace of the original total tensor energy at the integer d, restricted to the odd sector.

**Theorem 1.4 (Number of axes).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.card_axes`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.card_axes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are 48 signed axis indices.

**Theorem 1.5 (Restriction of actual axis modes).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.axisMode_on_odd`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.axisMode_on_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every p, integer n and odd state x, the full orbifold axis mode takes (0,x) to (0,L(p,n)x).

**Theorem 1.6 (Distinct axes commute).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_commute`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For p ≠ q and all integer m and n, L(p,m) commutes with L(q,n).

**Theorem 1.7 (Virasoro relation on the odd sector).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_virasoro`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_virasoro` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every p and integers m and n, the commutator is (m − n)L(p,m + n) plus (m³ − m)/24 times the identity when m + n = 0.

**Theorem 1.8 (Sum of the zero modes).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxis_totalL0`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxis_totalL0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every odd state, the sum of the 48 zero modes agrees on its underlying twisted vector with the original tensor L(0).

**Theorem 1.9 (Energy shift).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_mem_grade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_mem_grade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every axis and integers n and e, L(p,n) sends odd grade e into odd grade e − n.

**Theorem 1.10 (Ising cubic for each axis).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxis_cubic`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxis_cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each odd frame action satisfies the Ising cubic on its highest weights.

**Theorem 1.11 (Grade of a joint highest-weight vector).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_mem_grade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_mem_grade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A joint highest-weight vector with weights h(p) lies in an odd grade d ≥ 0, with d an integer equal to the sum of its 48 weights.

**Theorem 1.12 (Bounds in a known grade).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_degree_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_degree_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a joint highest-weight vector lies in the integer odd grade d, then 2 ≤ d ≤ 24.

**Theorem 1.13 (Bounded integral energy).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_bounded`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_bounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every joint highest-weight vector lies in an integer odd grade d with 2 ≤ d ≤ 24, and the sum of its 48 axis weights is d.

**Theorem 1.14 (Finite joint highest-weight generators).**

Lean statement: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.exists_finite_jointHighestWeight_generators`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.exists_finite_jointHighestWeight_generators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite set of odd Leech vectors generates the entire odd sector under strictly negative Virasoro modes of the 48 signed frame axes. Each generator lies in an integer total-energy grade 2 ≤ d ≤ 24 and is a joint highest-weight vector with each axis weight in {0, 1/2, 1/16}. Apply `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.exists_finite_jointHighestWeight_negativeModeSpan` to the actual odd modes and total-energy grades.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.OddSector`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.axisMode_on_odd`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.card_axes`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.exists_finite_jointHighestWeight_generators`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_bounded`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_degree_bounds`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.jointHighestWeight_mem_grade`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_commute`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_mem_grade`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxisMode_virasoro`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxis_cubic`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddAxis_totalL0`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration.oddGrade`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.exists_finite_jointHighestWeight_negativeModeSpan`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame.axis`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechNormFourFrame.charge`
- Dependency: [D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration](IsingJointGradedGeneration.md)
- Dependency: [D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage](IsingNegativeSectorCoverage.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame](../Lattice/LeechFrame/ActualLeechIsingFrame.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechNormFourFrame](../Lattice/LeechFrame/ActualLeechNormFourFrame.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/LeechLowSpectrum](../Lattice/LeechLowSpectrum.md)
