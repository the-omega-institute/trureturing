# Direction and lift of a rational rotor from two frames

## Abstract

Starting at 1, i, j or k, two consecutive lifted frames determine which of the four steps ±z and ±conj(z) was used, for z=(−3+4k)/5.

**Definition 1.1 (Signed bits).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.sign`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.sign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

True denotes +1 and false denotes −1.

**Definition 1.2 (Four unit generators).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.step`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quaternion 1+2k has squared norm five. Its square divided by five is z=(−3+4k)/5. The direction selects z or its conjugate and the lift multiplies the result by +1 or −1.

**Definition 1.3 (Fixed initial frame).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.basis`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.basis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four bit pairs select 1, i, j, and k in lexicographic order.

**Definition 1.4 (Adjacent lifted frames).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.frames`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.frames` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For initial frame h and the selected generator g, the ordered frames are h times consecutive powers of g, with exponents m and m+1.

**Definition 1.5 (Rotated spatial diagonal).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.position`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.position` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Left multiplication by q and right multiplication by its conjugate rotate the pure quaternion i+j+k when q has unit norm.

**Definition 1.6 (Three rational observations).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.readings`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.readings` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positions X and Y, measure the squared horizontal radius of X, the signed horizontal determinant of X and Y times the height of X, and the scalar part of the first conjugated lift times the second lift.

**Definition 1.7 (Observation setting).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.Setting`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.Setting` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A setting records the initial frame, direction bit and natural observation time.

**Definition 1.8 (Readings for a lift).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.observe`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.observe` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Select the lift bit while holding the initial frame, direction and time fixed, then read the corresponding pair of frames.

**Theorem 1.9 (Two readings distinguish both signs).**

$$\forall s \in \mathit{Setting},\; \forall b \in \mathit{Bool},\; \operatorname{observe}\left(s, b\right) = \operatorname{triple}\left(2, -\frac{48}{25} \cdot \operatorname{sign}\left(\operatorname{forward}\left(s\right)\right), -\frac{3}{5} \cdot \operatorname{sign}\left(b\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.two_beat_sign_readings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write δ for the direction sign and σ for the lift sign. The three entries are 2, −48δ/25 and −3σ/5. Thus the signed horizontal determinant multiplied by the first height identifies δ and the relative scalar identifies σ. The scalar determines the central sign of the relative step. Simultaneously negating both frames preserves that scalar. Recovering σ requires access to their relative lift.

For an axial power a+bk, its squared norm w equals one by induction. For an axial generator c+dk, quaternion multiplication gives the three entries 2w², 4cdw³, and cw. Left multiplication by i or j reverses both height and horizontal orientation. Their product keeps the same sign. Substitution of c=−3σ/5 and d=4σδ/5 gives the readings.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.Setting`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.basis`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.frames`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.observe`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.position`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.readings`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.sign`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.step`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.two_beat_sign_readings`
