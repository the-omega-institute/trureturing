# Nonattainment at Khandhawit's second threshold pair

## Abstract

At Khandhawit's analytic threshold, the second reduced angle pair cannot attain the hull area.

**Theorem 1.1 (The second angular pair does not attain the threshold area).**

$$\neg \operatorname{secondPairAttainmentClaim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.result` (`✓ std3`). ∎

*Resolves.* `Problems/khandhawit-threshold-second-pair-nonattainment` (refuted) by `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khandhawit-threshold-second-pair-nonattainment","declaration_gid":"D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

Theorem 2.7 of Khandhawit, arXiv:2612.00211v1, asks whether the second angular equality pair can attain the same hull area as the diagonal pair. The claim uses the balancing equation (37), the crossing of (41) and (42), and the independent threshold equation (44). The parameter lies strictly between 15/32 and 1/2, the balance angle between zero and pi/6, and the crossing angle between the balance angle and pi/6.

With the unit segment fixed, the hull contains a translated equilateral triangle of side 1/2 and a translated rectangle of sides a and (1−a)/2. Both translations range over the complex plane. The physical rectangle angle lies in [0, pi) and the triangle angle in [0, 2pi/3). The reduced class allows shifts by integer multiples of pi and pi/3, respectively, and simultaneous sign reversal. The claimed area is Lebesgue area exactly equal to one quarter of the cosine of pi/6 minus the balance angle.

Isometries reduce all four physical representatives to the same pair. In measure-preserving rectangle coordinates, equality in the height bound determines the hull from the segment endpoints and two triangle vertices. Equality in the weighted-width bound forces supporting contacts that this hull cannot supply. The refutation concerns the second pair at the threshold.

## References

- Truth anchor: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.result`
- Dependency: [D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Angles](KhandhawitThresholdNonattainment/Angles.md)
- Dependency: [D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/Placement](KhandhawitThresholdNonattainment/Placement.md)
- Dependency: [D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/SecondPair](KhandhawitThresholdNonattainment/SecondPair.md)
