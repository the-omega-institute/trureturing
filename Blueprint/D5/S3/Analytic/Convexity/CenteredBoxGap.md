# Exact centered gap for two coordinate boxes

## Abstract

The centered bilinear gap for two coordinate boxes has an attained minimum found by comparing two scalar values.

One box places a distinguished coordinate in the upper interval and all other coordinates in the lower interval. The other box uses a different distinguished coordinate. The closed intervals are ordered and may touch or have zero width. The gap compares the centered inner products of a vector from the first box with independent vectors from each box, multiplied by the number of coordinates.

**Theorem 1.1 (Attained scalar candidates).**

Lean statement: `D5/S3/Analytic/Convexity/CenteredBoxGap.lower_bound_and_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/CenteredBoxGap.lower_bound_and_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the competing coordinate of the first vector at the upper endpoint of the lower interval. A candidate is specified by one of the two upper-interval endpoints and how many of the remaining coordinates are assigned the lower endpoint. Every candidate is attained, and a real number bounds the gap uniformly from below exactly when it bounds every candidate from below.

Let w be the lower interval width, g the gap between intervals, e the upper interval width, and m the number of coordinates other than the two distinguished ones. For upper endpoint offset p and lower endpoint count L, the value is (ng − mw)p − 2Lw² − (e + (2(m − L) + 1)w) max(0, Lw − p).

For fixed comparison vectors, the centered score is linear in the first vector, so its corner bounds extend to the box by convexity. At a corner, the other vectors can be optimized coordinate by coordinate. A first vector with the competing coordinate at the bottom can be replaced by a corner whose competing coordinate is at the top and whose optimized gap is no larger. The count either stays fixed or increases by one.

**Theorem 1.2 (Two-value minimum and one-value positivity test).**

Lean statement: `D5/S3/Analytic/Convexity/CenteredBoxGap.sharp_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/CenteredBoxGap.sharp_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each upper-interval endpoint there is an optimal count. If the endpoint measured from the top of the lower interval is at least the lower width times the number of remaining coordinates, use that full count. Otherwise choose any integer from zero to m nearest to (2p + e + (2m + 3)w)/(4w). The smaller of the two resulting values is attained and is the exact minimum.

A strict bound holds everywhere exactly when it lies below this minimum. To test strict positivity it suffices to use the lower endpoint of the upper interval. A positive minimum at that endpoint forces all candidate values to be nondecreasing as the high coordinate increases.

## References

- Truth anchor: `D5/S3/Analytic/Convexity/CenteredBoxGap.lower_bound_and_attainment`
- Truth anchor: `D5/S3/Analytic/Convexity/CenteredBoxGap.sharp_minimum`
