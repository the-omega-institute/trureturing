# Six Relative Classes for One Axis

## Abstract

Six indexed classes span the relative C2 image of a single axis cyclic span.

Use lattice data with det(D.G) a unit and a fixed norm-four axis with B(a,a) = 4 and s² = 1. Write X and Y for the induced L(−2) and L(−1) on the axis relative quotient, and q for the projection.

**Theorem 1.1 (Cyclic span under a level-two relation on its generator).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.cyclic_image_span_six`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.cyclic_image_span_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose an odd twisted state v obeys L(−1)²v = c L(−2)v for a complex scalar c. The image of its negative-mode cyclic span equals the span of XⁱYʲq(v) with i in {0, 1, 2} and j in {0, 1}. The two operators commute, X³ is zero and all modes of index at most −3 vanish. These identities and the relation on q(v) make the displayed span stable under all negative modes. Each listed class comes from a negative word.

**Theorem 1.2 (Level two for the two nonzero Ising weights).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.odd_highest_weight_level_two`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.odd_highest_weight_level_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume L(0)v = hv and L(n)v = 0 for all n > 0, with h = 1/2 or h = 1/16. Rescaling the corresponding fixed-source null identity gives L(−1)²v = ((4h+2)/3)L(−2)v on the odd sector. This supplies the hypothesis for the six-class spanning statement. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_half_level_two` and `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_sixteenth_level_two`.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_half_level_two`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_sixteenth_level_two`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.cyclic_image_span_six`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.odd_highest_weight_level_two`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight](FixedSourceIsingHighestWeight.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Action](NormFourAxisRelativeC2Action.md)
