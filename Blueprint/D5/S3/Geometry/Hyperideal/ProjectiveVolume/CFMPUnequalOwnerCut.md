# Unequal owner budgets need genuinely weighted cuts

## Abstract

Unequal owner budgets need genuinely weighted cuts

**Theorem 1.1 (The literal weighted owner cut with its exact floor correction).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.actual_weighted_owner_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.actual_weighted_owner_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Select 136 actual physical corner inequalities in the corrected doubled carrier. Their multiset contains every occurrence of owner zero twice, each occurrence of owners two and six once, and 260 surplus occurrences. After subtraction of the floor contribution, the weighted cap is 136 normalized corner units. No geometric shared-length claim is inferred.

**Theorem 1.2 (The three-owner projection has two nontrivial weighted facets).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.three_owner_projection_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.three_owner_projection_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The type counts are two active triangles, four cells with just the first two owners, four with just the last two, 120 with only the middle owner, and 30 empty. The middle budget capacity depends on the minimum of the two triangle allocations. The eight inequalities characterize the aggregate model.

**Theorem 1.3 (Construct the four group loads directly from a feasible facet test).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.projection_group_allocation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.projection_group_allocation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Allocate the two outer loads by their minimum required triangle contributions and the middle-budget excess. Split the middle demand in proportion to the four remaining capacities, also covering the zero-capacity case. Group loads are assigned uniformly over identical cells; this final conversion is written, not a native assignment theorem.

**Theorem 1.4 (A positive target passes the unweighted cuts and fails the weighted cut).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.weighted_positive_fixture`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.weighted_positive_fixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base targets six, 124 and one have weighted value 137 against cap 136. Scale them by 999/1000 and add 1/10000 for each owner. Each nonempty subset has capacity at least six, so these tests still pass; the true weighted bound still fails even after setting a positive occurrence floor and scaling back to the original budget units.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.actual_weighted_owner_cut`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.projection_group_allocation`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.three_owner_projection_iff`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPUnequalOwnerCut.weighted_positive_fixture`
- Dependency: [D5/S3/Geometry/Hyperideal/CFMPConnectedMixedCapObstruction](../CFMPConnectedMixedCapObstruction.md)
