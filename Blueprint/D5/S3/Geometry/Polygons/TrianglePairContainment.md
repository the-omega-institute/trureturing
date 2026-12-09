# Exact pair intersections with rotated triangles

## Abstract

Direct similarities of a fixed triangle isolate every pair in one general-position sample.

**Theorem 1.1 (One sample realizes every pair).**

Lean statement: `D5/S3/Geometry/Polygons/TrianglePairContainment.exists_generalPosition_exact_pair_intersections`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/TrianglePairContainment.exists_generalPosition_exact_pair_intersections` (`✓ std3`). ∎

*Resolves.* `Problems/bose-2026-triangle-containment-arbitrary-rotation` (proved) by `D5/S3/Geometry/Polygons/TrianglePairContainment.exists_generalPosition_exact_pair_intersections`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bose-2026-triangle-containment-arbitrary-rotation","declaration_gid":"D5/S3/Geometry/Polygons/TrianglePairContainment.exists_generalPosition_exact_pair_intersections","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Prosenjit Bose, Bobby Miraftab, Tyler Tuttle (2026). *Containment Problems in Convex Sets*. DOI: [10.48550/arXiv.2611.08835](https://doi.org/10.48550/arXiv.2611.08835). URL: <https://arxiv.org/abs/2611.08835v1>.

*Commentary.*

Fix noncollinear vertices x, y, z in the complex plane and let T be their filled convex hull. For every integer n ≥ 2 there is one n-point sample given by an injective map p from Fin n into the complex plane. No three sample points are collinear. For any distinct indices i and j, the secant vector p(j) − p(i) differs from every real multiple of each original edge vector y − x, z − y, and x − z. For each such pair, one can choose a planar rotation, a positive uniform scale, and a translation so that the transformed T intersects the range of p in exactly {p(i), p(j)}.

Orient a longest side from u to v and send u to 0 and v to 1 by a direct similarity, with the apex at (a, b) where 0 < a < 1 and b > 0. Take p(i) = (i, εi²) on a shallow parabola. For all pairs use one ε > 0 with 2(n + 1)bε < a and with 2(n + 1)ε smaller than every positive finite slope of an original edge. Each secant has finite positive slope ε(i + j) below 2(n + 1)ε, so it is parallel to none of the original edges. Successive secants through three ordered indices have distinct slopes.

For i < j, set c = (p(j) − p(i))/(v − u). Use the positive scale |c|, rotation given by multiplication by c/|c|, and translation p(i) − cu. The base endpoints become p(i) and p(j), and the apex has relative horizontal position a − bε(i + j) strictly between 0 and 1. The filled copy lies in the vertical strip between the pair and on or above their secant. Points with indices outside the pair's interval lie outside the strip, and points with intermediate indices lie strictly below the secant.

In §8 (printed p. 21), the authors explicitly ask as future work what happens when the convex shape may rotate by any angle. For the triangle case, the exact intersections show that the universal guarantee of additional sample points is zero.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/TrianglePairContainment.exists_generalPosition_exact_pair_intersections`
