# The depth-three octant schedule count

## Abstract

A verified endpoint-fibre checker gives 60 eligible ordered octant schedules in 30 mirror pairs.

**Theorem 1.1 (The checker gives the ordered and paired counts).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.checksEndpointCounts_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.checksEndpointCounts_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In each fibre of the endpoint key, a departing pivot excludes itself. It also excludes its reflection when the reflection is a distinct member of the same fibre. Membership in that row determines whether there is a second exclusion. These rows form a disjoint partition of the ordered pairs.

The pairing theorem assumes symmetric exclusions on distinct members of the same endpoint fibre. One endpoint is the reflection of the other exactly when the reverse exclusion also holds. Under this premise, reversal preserves eligibility and a linear order selects one orientation.

**Theorem 1.2 (The native catalogue has 60 ordered schedules and 30 mirror pairs).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.native_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.native_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reflect the last pivot across the first two coordinates. The integer equal-outer-leg predicate becomes equality of the rational normalized endpoint keys. On these transformed pairs the reflected reverse simply swaps the endpoints.

Lean checks the pivot fibre total on the original depth-three frame. Lexicographic order of the departure pivots picks 30 representatives. The count answers the request at https://github.com/the-omega-institute/trureturing-requests/issues/1411.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.checksEndpointCounts_iff`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.native_counts`
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision](OctantLaunchLabelCollision.md)
