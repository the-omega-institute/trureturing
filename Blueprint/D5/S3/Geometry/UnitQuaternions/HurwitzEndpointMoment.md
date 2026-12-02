# A sixth moment detects native gate endpoint coincidence

## Abstract

A sixth moment of the Hurwitz units distinguishes two quaternion routes throughout the open interval except at one attainable angle.

**Definition 1.1 (Address coordinates).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.Address`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.Address` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An address is a triple of bits in i,j,k order.

**Definition 1.2 (Native gate alphabet).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.Gate`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.Gate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A gate is an ordered pair of addresses, acting on the left and right.

**Definition 1.3 (Sign convention).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.sign`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.sign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A set bit gives the real sign +1 and a clear bit gives −1.

**Definition 1.4 (The eight native addresses).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.unit`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.unit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An address gives three independent signs in i,j,k order. Its real coordinate is one half, and each imaginary coordinate is the associated sign divided by two.

**Definition 1.5 (Bilateral gate words).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.run`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.run` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A letter selects two addresses L and R and sends v to L v conjugate(R). The 64 letters act in chronological order. The empty word fixes its input.

**Definition 1.6 (Sixth moment of the 24 doubled units).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.moment`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.moment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the sixth powers of the real scalar projections onto the eight doubled signed coordinate axes and the sixteen four-coordinate sign vectors. Opposite directions give equal contributions.

**Theorem 1.7 (The sixth moment is invariant under every native word).**

$$\forall w \in \operatorname{List}\left(\mathit{Gate}\right),\; \forall v \in H,\; \operatorname{moment}\left(\operatorname{run}\left(w, v\right)\right) = \operatorname{moment}\left(v\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.native_word_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here H denotes all real Hamilton quaternions. Let e₁,e₂,e₃ be the first three elementary symmetric functions of the four squared coordinates. Expanding the sum over the directions gives 144e₁³ − 192e₁e₂ + 1152e₃. Left multiplication by each of the eight addresses and right multiplication by each conjugate preserve this polynomial. Induction gives the identity for an arbitrary finite word.

**Definition 1.8 (Broken endpoint numerator).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.broken`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.broken` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Put t = tan(a) and A = 1+t². For a hidden sign e, the numerator is (1, e t, e t, t²). Its normalized endpoint is the numerator divided by A.

**Definition 1.9 (Direct endpoint numerator).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.direct`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.direct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a hidden sign f, the direct numerator is (A, −f t A, f t(1−3t²), t²(3−t²)). Its normalized endpoint is the numerator divided by A².

**Definition 1.10 (Equality after independent gate words).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.coincides`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.coincides` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each route chooses its own hidden sign and its own word. With length none, both words have arbitrary finite lengths. With length some k, both words must have k+1 letters. The angle is the same on both routes.

**Theorem 1.11 (The unique interior coincidence angle).**

$$\forall n \in \operatorname{Option}\left(N\right),\; \forall a \in R,\; \left(0 < a \land a < \frac{\pi}{4}\right) \Rightarrow \left(\operatorname{coincides}\left(n, \operatorname{tan}\left(a\right)\right) \Leftrightarrow a = \frac{\pi}{8}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.native_coincidence_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With 0 < t < 1, equality of the two endpoints forces equality of their sixth moments. Their cleared difference factors as −1536 t⁶(t−1)²(t+1)²(t²−5)(1+t²)³(t²−2t−1)(t²+2t−1). Only the last factor can vanish. The tangent double-angle formula and strict monotonicity give a = π/8.

At that angle take the negative broken sign with imaginary address signs (++−,−++) and the positive direct sign with (−−−,−−+). Direct substitution gives equality after one letter on each route. Appending k identical letters to both sides gives every prescribed positive common length.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.Address`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.Gate`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.broken`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.coincides`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.direct`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.moment`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.native_coincidence_iff`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.native_word_moment`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.run`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.sign`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.unit`
