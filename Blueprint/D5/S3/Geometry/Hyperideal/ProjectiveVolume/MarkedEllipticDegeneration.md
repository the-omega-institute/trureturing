# Peripheral degeneration and the commuting longitudinal correction

## Abstract

Peripheral degeneration and the commuting longitudinal correction

**Theorem 1.1 (The two nearby faces meet at a genuine hyperboloid point).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.positive_rotation_has_hyperbolic_fixed_point`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.positive_rotation_has_hyperbolic_fixed_point` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pair of spacelike reflections preserves the Lorentz form and has a common timelike fixed point at the reciprocal light-cone coordinates. Its finite word has the marked parabolic limit, but it does not by itself give a simultaneous flat peripheral family.

**Theorem 1.2 (The commutator remembers both degeneration parameters).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.powered_commutator_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.powered_commutator_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact two-by-two recurrence for all powers of the old face pair gives a single entry of its difference of products with the polar pair. The difference is the product of the two reduced rotation coefficients and the sum of the approach parameters.

**Theorem 1.3 (No nonempty old word commutes with the second elliptic pair near the cusp).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.nonempty_old_word_cannot_be_commuting_torus_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.nonempty_old_word_cannot_be_commuting_torus_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The powered rotation coefficient tends to four times the old winding count. Hence two independent small strictly positive rates always give a nonzero commutator in the frozen opposite-pair chart. A commuting zero-angle limit cannot justify prelimit torus descent.

**Theorem 1.4 (The complementary longitudinal boost commutes with every old winding).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.longitudinal_commutes_with_old_word`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.longitudinal_commutes_with_old_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The old rotation changes the transverse block only. In the complementary time-axis block, an explicit rational boost commutes with all powers of the old pair. The Lorentz identity and absence of a future timelike fixed point for the nonzero boost are separate native facts.

**Theorem 1.5 (The commuting word has the required old-polar marked parabolic limit).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.commuting_word_has_joint_marked_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.commuting_word_has_joint_marked_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The joint limit allows the Cayley parameter and the radial parameter to approach their base values without a rate restriction, even with varying input point. This certifies the nearby marked Lorentz model, not coincidence with the actual finite-angle seam transports of the global carrier.

**Theorem 1.6 (The normalized longitudinal to winding coefficient tends to inverse winding).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.normalized_peripheral_speed_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.normalized_peripheral_speed_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same transverse normalization cancels between the two block entries; the scalar ratio tends to one over the winding count. Translating this scalar into geometric rapidity and angle uses their local hyperbolic-sine and sine branches, and transferring it to the actual seam carrier is not claimed.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.commuting_word_has_joint_marked_limit`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.longitudinal_commutes_with_old_word`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.nonempty_old_word_cannot_be_commuting_torus_lift`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.normalized_peripheral_speed_ratio`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.positive_rotation_has_hyperbolic_fixed_point`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.powered_commutator_coordinate`
