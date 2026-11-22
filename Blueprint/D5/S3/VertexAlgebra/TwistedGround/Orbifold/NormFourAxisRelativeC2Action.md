# Negative Axis Modes on the Relative Quotient

## Abstract

Negative modes of one norm-four axis descend to its odd relative C2 quotient.

Assume det(D.G) is a unit, B(a,a) = 4, and s² = 1. A fixed-source mode ρ(u,p) with u an axis vacuum descendant and p ≤ 0 preserves the axis relative C2 subspace. Commuting it past a generator ρ(v,−2) leaves terms with outer indices p−2−i ≤ −2 and sources still in the vacuum descendant space. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsing.odd_commutator`.

**Definition 1.1 (Descended Virasoro mode).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For n ≤ −1, L(n) is a fixed-source mode at index n+1 ≤ 0. It induces an endomorphism that sends the class of m to the class of L(n)m.

**Theorem 1.2 (Higher negative modes vanish).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.axisMode_zero_mod`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.axisMode_zero_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≤ −3, the fixed-source index is at most −2, so the class of L(n)m is zero for every m.

**Theorem 1.3 (The two remaining modes commute).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode_commute`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Before projection, the commutator [L(−1), L(−2)] is L(−3). Its class is zero on every input.

**Theorem 1.4 (Cubic nilpotence as an operator).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode_cube`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each representative the cube of the descended mode is the class of L(−2) cubed applied to that representative. Surjectivity of the projection gives a zero endomorphism.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsing.odd_commutator`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.axisMode_zero_mod`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode_commute`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action.quotientMode_cube`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsing](FixedSourceIsing.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube](NormFourAxisRelativeC2Cube.md)
