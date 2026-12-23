# The mirror locus of the native Hurwitz action

## Abstract

The short-root discriminant determines when quaternion conjugation preserves the Hurwitz orbit.

**Theorem 1.1 (Native gate words preserve the short-root discriminant).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant.native_word_preserves`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant.native_word_preserves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Left multiplication by each signed Hurwitz unit preserves the degree-twelve product. Conjugation negates that product, so the corresponding right multiplications also preserve it. Induction extends the identity to a native gate word.

**Theorem 1.2 (The mirror has the same orbit exactly on a short-root hyperplane).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant.mirror_orbit_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant.mirror_orbit_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Orbit invariance and the sign under conjugation force the discriminant to vanish at any coincidence. If it vanishes, one Hurwitz reference line is orthogonal to the input. Reflection across that hyperplane fixes the input and is conjugation followed by the specified bilateral action.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant.mirror_orbit_iff`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant.native_word_preserves`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment](HurwitzEndpointMoment.md)
