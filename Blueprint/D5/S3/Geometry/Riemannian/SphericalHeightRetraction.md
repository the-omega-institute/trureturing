# Normalized tangent steps for the height potential

## Abstract

Sharp fixed-step height descent on the real unit sphere.

**Definition 1.1 (The normalized tangent step).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In a real inner-product space take a height vector p and a unit point x, and set t = ⟨p,x⟩. The height potential is x ↦ ⟨p,x⟩. For any real step size η, the step applies Mathlib's NormedSpace.normalize to the raw point y = (1 + ηt)x − ηp, giving y/‖y‖. The fixed-point, descent and orbit classifications use a unit height axis p.

**Theorem 1.2 (The tangent height gradient).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.tangent_gradient`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.tangent_gradient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a unit x the vector p − tx is orthogonal to x. For each w orthogonal to x, its pairing with w is ⟨p,w⟩, the height differential along w. Subtracting η times this tangent gradient from x gives the raw point y.

**Theorem 1.3 (Exact norm, height, and overlap of the normalized step).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_geometry`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary p, unit x, and real η, put q = ‖p‖² − t² and d = √(1 + η²q). The tangent gradient p − tx has squared norm q and is orthogonal to x, so the raw step has norm d ≥ 1. The normalized point has unit norm, height (t − ηq)/d, and inner product 1/d with x. When p is unit, q = 1 − t².

**Theorem 1.4 (Exactly which unit points are fixed).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a unit height axis p, a unit point x, and any real step size η, the normalized step fixes x exactly when η = 0, x = p, or x = −p. In each case the raw point is x and normalization leaves it unchanged. At a nonpolar point q > 0, so a nonzero step has d > 1 and overlap 1/d < 1 with x. The north and south poles have heights 1 and −1.

**Theorem 1.5 (Strict descent through the step size two).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.height_descends`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.height_descends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and a nonpolar unit x, −1 < t < 1 and q > 0. Rationalizing d − 1 gives the height drop ηq(d + 1 + ηt)/(d(d + 1)). For 0 < η ≤ 2, the factor d + 1 + ηt is at least 2 + ηt, which is strictly positive because t > −1. Equality of heights in this step range occurs only at the poles.

**Definition 1.6 (The critical height).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.criticalHeight`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.criticalHeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For η > 2 the critical height is c = −(1 + √(1 + 2η²))/(2η). It satisfies −1 < c < 0 and d(c) = −(1 + ηc), where d(t) = √(1 + η²(1 − t²)). The negative root of 2(ηc)² + 2ηc = η² satisfies the required sign, so taking the square root recovers this equality.

**Theorem 1.7 (Ascent and descent across the critical latitude).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.height_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.height_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p, η > 2, and a nonpolar unit point, the factor d(t) + 1 + ηt increases strictly up to t = 0 because d(t) is nondecreasing on [−1,0]. It vanishes at c and is positive for t ≥ 0. Thus the new height exceeds t for t < c, equals t at c, and is smaller for t > c.

**Theorem 1.8 (Reflection on the critical latitude).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_at_critical`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_at_critical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and η > 2, the step sends each unit point x of height c to 2cp − x. In the decomposition x = cp + v with v orthogonal to p, the axial component stays fixed and the transverse component changes to −v.

**Theorem 1.9 (Exactly which unit points have period two).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.two_cycle_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.two_cycle_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p, unit x, and η > 0, the step sends x to a distinct point and returns to x on the second application exactly when η > 2 and t = c. In a two-cycle, symmetry of the mutual inner product makes the two normalization factors equal. Their squares give equal q, and subtracting the height equations gives equal heights. The fixed poles and strict descent then leave only the critical latitude above step size two. Conversely, the critical latitude is preserved and the step negates its nonzero transverse component, so the first step changes x and the second restores it.

**Theorem 1.10 (An explicit period-two orbit).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.critical_two_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.critical_two_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and η > 2, let u be any unit vector orthogonal to p and write a = √(1 − c²). The two unit points cp + au and cp − au both have height c and are distinct since a > 0. At height c the transverse coefficient (1 + ηc)/d(c) is −1. The height stays at c, so the step exchanges these points.

**Theorem 1.11 (Universal strict descent, including the two-point sphere).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.universal_descent_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.universal_descent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and η > 0, strict descent holds at every nonpolar unit point exactly when η ≤ 2 or there is no unit direction orthogonal to p. A nonpolar unit point has a nonzero transverse component, which can be normalized to such a direction. Without one, the sphere consists of the two fixed poles. With one, every η > 2 admits the displayed orbit of distinct points at equal height.

## References

- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.criticalHeight`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.critical_two_cycle`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.height_comparison`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.height_descends`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_at_critical`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_fixed_iff`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.step_geometry`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.tangent_gradient`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.two_cycle_iff`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRetraction.universal_descent_iff`
