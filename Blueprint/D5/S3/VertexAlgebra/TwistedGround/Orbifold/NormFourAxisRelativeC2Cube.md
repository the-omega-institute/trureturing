# The Cubic Relation on Odd Relative C2 Classes

## Abstract

The vacuum cubic relation kills three applications of the odd axis mode L(−2) modulo relative C2.

Assume det(D.G) is a unit, B(a,a) = 4, and s² = 1. For the fixed norm-four state e, the Virasoro mode L(n) on the odd twisted sector is ρ(e,n+1).

**Theorem 1.1 (Vacuum C2 sources act trivially by their minus-one mode).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube.vacuum_c2_acts_trivially`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube.vacuum_c2_acts_trivially` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a vacuum descendant u in the ambient vacuum C2 subspace, the class of ρ(u,−1)m is zero for every odd twisted state m. The mode evaluation is linear in the fixed source, so the result for each actual minus-two product extends to their span. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.minus_two_iterate_mem`.

**Theorem 1.2 (The cube of L(−2) kills every odd class).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube.axis_cube_mod`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube.axis_cube_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The level-six vacuum null relation puts L(−2)³ applied to the vacuum in vacuum C2. Vacuum creation and associativity modulo vacuum C2 put the left-associated minus-one cube (e_(−1)e)_(−1)e in that subspace. See `D5/S3/VertexAlgebra/Lattice/NormFourVacuumNull.level_six_vacuum_null` and `D5/S3/VertexAlgebra/Lattice/NormFourVacuumC2Algebra`.

The minus-one mode of that cube has zero relative class on every odd twisted state. Two applications of the minus-one iterate identity identify its class with that of ρ(e,−1)³m, which is L(−2)³m. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product.minus_one_iterate_mod`.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Lattice/NormFourVacuumNull.level_six_vacuum_null`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.minus_two_iterate_mem`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube.axis_cube_mod`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube.vacuum_c2_acts_trivially`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product.minus_one_iterate_mod`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product](NormFourAxisRelativeC2Product.md)
- Narrative reference: [D5/S3/VertexAlgebra/Lattice/NormFourVacuumC2Algebra](../../Lattice/NormFourVacuumC2Algebra.md)
