# Joint Cyclic Reduction in the Actual Leech Relative Quotient

## Abstract

A finite family spans the odd relative C2 image of each Leech joint highest-weight cyclic span.

**Definition 1.1 (Representatives indexed by axis exponents).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.representative`

*Formalization.* `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.representative` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an odd twisted vector v, apply the product of XₚⁱYₚʲ to its class, where Xₚ and Yₚ are the descended Lₚ(−2) and Lₚ(−1). Choose i in {0, 1, 2} and j in {0, 1} independently for each axis p. Commutativity makes the product independent of axis order.

**Theorem 1.2 (Size of the indexing family).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.exponent_family_count`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.exponent_family_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 48 signed axes give 6^48 exponent assignments, hence at most 6^48 distinct classes per v.

**Theorem 1.3 (Reduction of each negative word).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.negativeWord_reduce`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.negativeWord_reduce` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each axis p, assume Lₚ(0)v = hₚv for hₚ in {0, 1/2, 1/16} and Lₚ(n)v = 0 for n > 0. The class of every negative word on v is a scalar multiple of a single representative. An outer mode commutes past the other axis factors. At its own factor Lₚ(−2) increments i, and Lₚ(−1) either increments j or uses the square relation on v to reset j and increment i with its scalar. A third Xₚ factor or a mode at index at most −3 gives zero.

**Theorem 1.4 (Exact span for one joint cyclic vector).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.joint_cyclic_image_span`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.joint_cyclic_image_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same highest-weight hypotheses on v, its joint negative-mode cyclic span maps onto the span of the indicated representatives. The reverse inclusion uses the word obtained by concatenating the chosen powers for all axes.

Passing from one cyclic vector to the whole odd sector uses the separately proved finite joint generation theorem. The cofiniteness proof identifies its odd modes with these modes through their common assembled frame action.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.exponent_family_count`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.joint_cyclic_image_span`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.negativeWord_reduce`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2.representative`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action](ActualLeechJointIsingC2Action.md)
