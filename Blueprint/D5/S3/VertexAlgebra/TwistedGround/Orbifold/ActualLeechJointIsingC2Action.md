# The Actual Leech Axis Actions on the Odd Relative Quotient

## Abstract

The signed Leech axis modes act and commute on the full odd relative C2 quotient.

For lattice data with det(D.G) a unit, the full odd relative C2 subspace allows every fixed lattice source. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionC2.relativeOddC2`.

**Theorem 1.1 (Preservation by nonpositive fixed-source modes).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.fixed_mode_preserves_relativeOddC2`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.fixed_mode_preserves_relativeOddC2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation puts the image of every fixed-source mode of index at most −2 in full odd relative C2. Commuting a nonpositive mode past a minus-two generator gives correction terms at indices at most −2, so every such mode preserves the subspace.

**Theorem 1.2 (From one axis to all fixed sources).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.axis_relativeC2_le`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.axis_relativeC2_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For such lattice data, each generating product of the relative C2 subspace of an axis is a generating product for full odd relative C2, by inclusion of its source.

**Theorem 1.3 (Agreement with the assembled frame).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.axisMode_on_odd`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.axisMode_on_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each actual signed Leech axis p, applying its assembled Virasoro mode to (0,v) gives (0, Lₚ(n)v), with Lₚ(n) the corresponding fixed-source mode on Leech odd states.

**Theorem 1.4 (Vanishing below mode minus two).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientMode_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientMode_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each actual Leech axis, n ≤ −3 gives a fixed-source coefficient at most −2. The induced endomorphism of the full odd relative quotient is zero.

**Theorem 1.5 (Pairwise commutativity of the negative quotient modes).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientModes_commute`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientModes_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct actual Leech axes, the frame modes already commute on the assembled carrier. On the same axis equal indices commute, while unequal negative indices have a Virasoro commutator proportional to Lₚ(m+n), with m+n ≤ −3 and zero central term. It vanishes upon projection. The distinct-axis input is `D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame.axis_modes_commute`.

**Theorem 1.6 (Cubic nilpotence on the common quotient).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientMode_cube`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientMode_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each actual frame charge has norm four and each sign squares to one. Apply the rank-one cubic relation and include that axis relative subspace in the full one. The descended Lₚ(−2) cubed is zero.

**Theorem 1.7 (Square of the first descendant on the cyclic vector).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.odd_highest_weight_square`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.odd_highest_weight_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an odd highest-weight vector v of the actual axis p, assume Lₚ(0)v = hv, all positive modes kill v, and h is 0, 1/2, or 1/16. Then Lₚ(−1)²v = c Lₚ(−2)v, with c = 0, 4/3, or 3/4 respectively. At weight zero the first descendant itself vanishes. See `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_zero_level_one` and `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.odd_highest_weight_level_two`.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame.axis_modes_commute`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionC2.relativeOddC2`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.axisMode_on_odd`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.axis_relativeC2_le`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.fixed_mode_preserves_relativeOddC2`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.odd_highest_weight_square`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientMode_cube`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientMode_eq_zero`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2Action.quotientModes_commute`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingHighestWeight.highest_weight_zero_level_one`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic.odd_highest_weight_level_two`
- Dependency: [D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechIsingFrame](../../Lattice/LeechFrame/ActualLeechIsingFrame.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/LeechFrame/ActualLeechNormFourFrame](../../Lattice/LeechFrame/ActualLeechNormFourFrame.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionC2](ActualLeechExtensionC2.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic](NormFourAxisRelativeC2Cyclic.md)
