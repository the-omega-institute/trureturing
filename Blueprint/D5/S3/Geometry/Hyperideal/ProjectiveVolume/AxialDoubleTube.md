# Disjoint collars for the actual small-angle hyperideal sectors

## Abstract

Disjoint collars for the actual small-angle hyperideal sectors

**Theorem 1.1 (The whole radial disk remains strictly inside a nonincident wall).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.whole_disk_clear`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.whole_disk_clear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The future axial projection of a unit spacelike wall normal determines the exact transverse norm budget. The strict comparison holds for every screen direction and every axial parameter. For a nonincident polar wall, solve the literal signed vertex Gram equations to obtain the projection. For a nonincident old wall, the reciprocal inverse column supplies the correct normalized budget.

**Theorem 1.2 (Small physical Gram perturbations bound the actual reciprocal column).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.reciprocal_column_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.reciprocal_column_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the literal four-tip coordinates the ideal inverse has entries of modulus one quarter. Each perturbed row has three bounded coefficients. The explicit contraction makes every column coordinate at most one half in modulus; the diagonal bound consumes the actual normalization of each old wall.

**Theorem 1.3 (Axes meeting one cap stay farther apart than the sum of their collar radii).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.incident_pair_collar`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.incident_pair_collar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two cap feet are the actual normalized Lorentz projections. Their distance numerator is the product of the two axial Gram lengths plus the cross Gram value. Axial movement cannot reduce this distance, while the corresponding radius-sum numerator replaces that final cross value by one.

**Theorem 1.4 (The separated-axis estimate also covers opposite physical edges).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.opposite_pair_collar`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.opposite_pair_collar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In each future axis plane the unit Lorentz condition bounds the sum of the two positive hyperideal coefficients. The literal four cross entries are all at most minus one, so multiplying those coefficient sums gives the required strict separation in the near-ideal range. No comparability of individual degeneration rates is needed.

**Theorem 1.5 (The actual Fermi coordinate derivatives are orthogonal).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.fermi_metric`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.fermi_metric` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The radial, axial and angular derivatives in the axis null frame have their exact diagonal metric coefficients. The per-cell radial slab and the gluing of its literal old-face and polar-cap sectors are written geometry, supported by exact carrier replay, and are not a full native quotient or general CFMP solution.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.fermi_metric`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.incident_pair_collar`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.opposite_pair_collar`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.reciprocal_column_bound`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.whole_disk_clear`
