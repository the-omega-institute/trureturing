# Face parity and matching saturation

## Abstract

Parity markings at saturated face counts correspond to shared-wall matchings.

Each distinct wall has one or two distinct incident cells. Each cell is incident to at most three walls and has a single cap. A marking selects sets of walls and caps. Every cell has an even total of selected incident faces precisely when its cap bit equals the number of selected incident walls modulo two. Let W and C count marked walls and caps, E count marked exposed walls, and B count cells incident to at least two marked walls.

**Theorem 1.1 (Double counting the parity defect).**

$$2W=C+E+2B$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/WallParityMatching.parity_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing marked wall incidences over cells counts an exposed wall once and a shared wall twice. At cell degrees zero through three, the degree equals its cap bit plus twice the indicator of degree at least two. Comparing the sums gives the defect formula.

**Theorem 1.2 (Saturated markings are matchings).**

$$(Even\land2W=C)\iff(Matching\land Caps=Covered)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/WallParityMatching.even_saturated_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Saturation makes both nonnegative defect terms vanish. Every marked wall is shared and at most one marked wall meets each cell. Conversely such a matching, with one marked cap at each covered cell, satisfies parity and saturation.

**Theorem 1.3 (Recovering quotas from area).**

$$Area(m)=Area(r)\iff Quotas(m)=Quotas(r)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/WallParityMatching.area_eq_iff_sameQuotas` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a marking m and reference r, summing each marked face area once gives a sum of type areas with natural multiplicities. Rational linear independence makes the coefficients unique, including when some types have multiplicity zero.

**Definition 1.4 (From an exact-area query to a matching).**

$$AreaWitnesses(r)\Leftrightarrow QuotaMatchings(r)$$

*Formalization.* `D5/S3/Geometry/Gluing/WallParityMatching.areaMatchingEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The reference marking specifies the type quotas, with cap count equal to twice its wall count. Parity is required only of witnesses. Their wall sets and the matching quota fiber are in bijection.

For a disk built from triangular cells these statements give the finite interface used in the reduction. The spherical realization must supply the incidence data and prove rational independence of the realized type areas. The path gadgets and their size and bit-complexity estimates also require separate proofs.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/WallParityMatching.areaMatchingEquiv`
- Truth anchor: `D5/S3/Geometry/Gluing/WallParityMatching.area_eq_iff_sameQuotas`
- Truth anchor: `D5/S3/Geometry/Gluing/WallParityMatching.even_saturated_iff`
- Truth anchor: `D5/S3/Geometry/Gluing/WallParityMatching.parity_defect`
