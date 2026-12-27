# Normal form for depth-one affine shears

## Abstract

A depth-one family of coordinate shears has independent affine coefficients on its prescribed edges, diagonal and translations.

**Definition 1.1 (Affine coefficient evaluation).**

Lean statement: `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.evaluate`

*Formalization.* `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.evaluate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Split the coordinates over a field into source and target blocks. Each target has a finite set of allowed source coordinates. At each coordinate the evaluation uses its own slope and shift. At each target it also adds the specified multiples of the allowed source coordinates.

**Definition 1.2 (The generated transformation monoid).**

Lean statement: `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.generated`

*Formalization.* `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.generated` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Allow every coordinatewise affine map, including zero slopes. For each prescribed edge, also allow the map that adds the source coordinate to the target and preserves all other coordinates.

**Theorem 1.3 (Unique coefficients and exact generation).**

Lean statement: `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.normal_form`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.normal_form` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero and the individual coordinate basis vectors determine every coefficient. If the total edge set is finite, the maps with these coefficients are exactly the generated transformations.

An infinite star shows why finite incoming sets alone cannot give unrestricted generation. With one source and infinitely many targets, any finite product of generators makes only finitely many targets depend on the source. The normal form with coefficient one on every edge is therefore outside the generated monoid.

For a nonzero coefficient, scale its source before the unit shear and undo the source scaling afterwards. For a zero coefficient, use the identity. Each shear preserves every source coordinate, so the weighted shears add their contributions independently. Apply the target slopes before the shears, and then apply the source slopes and all translations. This works for arbitrary slopes on both blocks, including zero.

In a composite, the new coefficient on an edge is the sum of its two original coefficients scaled by the appropriate target and source slopes. The source shifts entering the second map contribute to the new target shifts. This keeps the composite in the stated normal form.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.evaluate`
- Truth anchor: `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.generated`
- Truth anchor: `D5/S3/Algebra/FiniteRings/DepthOneAffineShears.normal_form`
- Dependency: [D5/S3/Algebra/FiniteRings/AffineOppositeRecovery](AffineOppositeRecovery.md)
