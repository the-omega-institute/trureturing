# Lifting marked Klein relations in the native quaternion gate group

## Abstract

The throat commutator gives the central sign of a marked Klein relation. In the native Hurwitz group, 72 of the 576 projective pairs are obstructed.

The marked vertical gate sends q to x q⁻¹ y⁻¹ and the horizontal gate sends q to u q v⁻¹. Their factors are unit quaternions. On a unit input, q⁻¹ is quaternion conjugation. The native finite group uses the 24 Hurwitz units. The lifting question is specified in formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1455.

**Theorem 1.1 (The sign of the marked relation).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.loop_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.loop_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any marked throat and horizontal gate on the real unit quaternions, put h = xy and choose a sign ε in {1, −1}. The word A B A⁻¹ B sends every unit input q to εq exactly when x v x⁻¹ equals u⁻¹ up to sign and h u h⁻¹ u⁻¹ = ε. Equivalently, the second condition is h u = ε u h. The positive sign gives A B A⁻¹ = B⁻¹. The negative sign gives its negative and obstructs a signed lift of the projective relation.

**Theorem 1.2 (Independence of the chosen linear representatives).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.loop_sign_invariant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.loop_sign_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Changing the linear sign of A, of B, or of both gives the identical marked word on every unit input. Each change is realized by negating the left factor of the corresponding gate.

**Theorem 1.3 (Horizontal choices for a prescribed throat).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.fixed_throat_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.fixed_throat_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The twelve projective unit labels come from 1, i, j, k and the eight native Hurwitz rotors with real part 1/2. For each left horizontal label u, the projective right-factor condition forces one right label v. A positive relation requires the cross product of the imaginary parts of h and u to vanish. A negative relation requires both real parts and the imaginary dot product to vanish.

For a central, imaginary coordinate, or half-integral throat class, the numbers of projective, liftable projective, and obstructed horizontal choices are respectively (12, 12, 0), (4, 2, 2), and (3, 3, 0). The numbers of signed choices are 24, 4, and 6, since each liftable choice has two linear signs.

**Theorem 1.4 (Counting marked decompositions in a fixed frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.fixed_frame_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.fixed_frame_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every projective throat class h has twelve ordered decompositions xy as projective units. For any subset of the classes, weight the three horizontal counts by these fibre sizes. Across all twelve classes there are 576 projective pairs, of which 504 lift and 72 are obstructed. The frame and generator labels are fixed throughout the count.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.fixed_frame_counts`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.fixed_throat_counts`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.loop_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64KleinLoopLifts.loop_sign_invariant`
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](HurwitzGateRelation.md)
