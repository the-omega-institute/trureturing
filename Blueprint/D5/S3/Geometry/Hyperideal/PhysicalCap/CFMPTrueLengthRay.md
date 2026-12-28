# Actual Gram determinant and all-time tied maximal or triangle-dominant true-length rays

## Abstract

CFMPTrueLengthRay

**Theorem 1.1 (Actual Gram opposite-product determinant expansion).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.gram_opposite_product_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.gram_opposite_product_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original six-cosh Gram determinant is exactly the signed sum of single-edge squares, physical triangle products, opposite product squares and pairwise opposite products.

**Theorem 1.2 (Exact hyperbolic product-to-sum identity).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.cosh_pair_product`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.cosh_pair_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Twice the cosh product equals the sum of cosh of the sum and difference of the two real lengths.

**Theorem 1.3 (Tied opposite product difference bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_opposite_product_difference_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_opposite_product_difference_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative lengths with equal opposite sums satisfy the explicit square-difference upper bound by their four squared cosh values.

**Theorem 1.4 (Remaining pair product bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.remaining_pair_product_le`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.remaining_pair_product_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The third pair's nonnegative lengths have sum no larger than the tied maximal opposite sums, so its cosh product is at most the sum of the maximal pair products.

**Theorem 1.5 (Actual Gram strict negativity for tied maximal length sums).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_maximal_pair_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_maximal_pair_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The genuine original cosh Gram determinant is strictly negative for six nonnegative lengths whenever the specified two opposite sums tie and dominate the remaining sum.

**Theorem 1.6 (All-time true-length-ray Gram strict negativity).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_maximal_ray_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_maximal_ray_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every nonnegative ray parameter and nonnegative shared local rates with the specified two maximal opposite sums equal, the actual original determinant remains strictly negative. The complete asymptotic angle fan and positive-target escaping carrier are written theory, not claimed native here.

**Theorem 1.7 (Three-coordinate cube variance bound).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.cube_plane_variance_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.cube_plane_variance_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three real coordinates in the unit interval, the stated sum of squared orthogonal plane coordinate differences is at most four.

**Definition 1.8 (Normalized triangle Schur matrix).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangleSchur`

*Formalization.* `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangleSchur` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This explicit real three by three matrix is twice identity minus the three rank-one forms from constant, z and y coordinate vectors.

**Definition 1.9 (Normalized actual triangle Gram matrix).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangleNormalized`

*Formalization.* `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangleNormalized` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This explicit four by four symmetric matrix has a scalar last pivot one and the given triangle block and star column.

**Theorem 1.10 (Bounded cube Schur determinant strict negativity).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_schur_det_negative`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_schur_det_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the two triples in the real unit cube, the exact normalized triangle Schur determinant is negative, by the explicit basis congruence and completed-square certificate.

**Theorem 1.11 (Exact normalized Gram Schur identity).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.normalized_triangle_schur_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.normalized_triangle_schur_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four dimensional normalized triangle determinant equals the scalar-pivot three dimensional Schur determinant.

**Theorem 1.12 (Normalized triangle Gram determinant strict negativity).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.normalized_triangle_det_negative`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.normalized_triangle_det_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the two bounded triples, the full normalized four by four Gram determinant is strictly negative.

**Theorem 1.13 (Ordinary Gram from positive triangle potentials).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominant_lengths_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominant_lengths_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the three nonnegative triangle potentials and three bounded nonnegative star lengths, the actual original real-cosh Gram determinant is strictly negative.

**Theorem 1.14 (All-time ordinary ray from triangle potentials).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominant_ray_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominant_ray_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same actual original Gram sign holds along every nonnegative common time scaling of those triangle potentials and bounded star rates.

**Theorem 1.15 (Triangle dominance in actual length coordinates).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominance_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominance_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the three opposite length sums are at most half the stated physical triangle sum and the star lengths are nonnegative, the actual original cosh Gram determinant is strictly negative.

**Theorem 1.16 (All-time ordinary triangle-dominant length ray).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominance_ray_ordinary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominance_ray_ordinary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every nonnegative time, the actual original cosh Gram determinant is strictly negative under the three direct triangle dominance rate inequalities. Geometric ordinary metrics additionally use positive actual lengths; the complete asymptotic angle fan is separately proved in the written source.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.cosh_pair_product`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.cube_plane_variance_bound`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.gram_opposite_product_expansion`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.normalized_triangle_det_negative`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.normalized_triangle_schur_identity`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.remaining_pair_product_le`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_maximal_pair_ordinary`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_maximal_ray_ordinary`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.tied_opposite_product_difference_sq`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangleNormalized`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangleSchur`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominance_ordinary`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominance_ray_ordinary`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominant_lengths_ordinary`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_dominant_ray_ordinary`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPTrueLengthRay.triangle_schur_det_negative`
- Dependency: [D5/S3/Geometry/Hyperideal/OriginalCosineDeterminantInterface](../OriginalCosineDeterminantInterface.md)
