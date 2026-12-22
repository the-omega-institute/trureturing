# Smarandache’s skew-line sphere locus

## Abstract

The strict skew-line construction on two intersecting spheres gives a sphere with its two axial poles removed.

The last sentence of Open Problem 9.2 asks “The locus has to be investigated for the case when M1M2 and O1O2 are in different planes.” The two lines are interpreted as skew, so they share no affine plane. Florentin Smarandache, Nine Solved and Nine Open Problems in Elementary Geometry, arXiv:1003.2153v4, PDF page 11. https://arxiv.org/pdf/1003.2153v4#page=11

**Definition 1.1 (Internal division in a prescribed ratio).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.ratioPoint`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.ratioPoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For points p and q and k > 0, put λ = k/(1+k). The point p + λ(q − p) lies strictly between distinct p and q and has distance to p equal to k times its distance to q. The ratios for the center segment and the segment of second intersections use the same ordering.

**Definition 1.2 (Skew lines by linear independence).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.Skew`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.Skew` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With origin at the first center, the axis direction, displacement to the anchor and constructing direction are linearly independent. A common affine plane would contain the first center and all three displacement vectors in its direction space. Conversely, if the vectors are dependent, their span has dimension at most two and is contained in a plane through that center. Independence also forces the constructing direction to be nonzero.

**Definition 1.3 (Oriented unit axis).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.axisUnit`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.axisUnit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For distinct centers c₁ and c₂, divide c₂ − c₁ by its norm. The orientation is from the first center toward the second.

**Definition 1.4 (Strict skew-line construction).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.InLocus`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.InLocus` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose an anchor on both sphere surfaces and one direction giving a line skew to the center axis. Choose two distinct nonzero line parameters, one for each sphere surface in order. These give two distinct second intersections, each different from the anchor. The output is their internal ratio point when k > 0.

**Theorem 1.5 (Exactly the sphere minus two poles).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.result`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.result` (`✓ std3`). ∎

*Resolves.* `Problems/smarandache-skew-sphere-locus` (proved) by `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"smarandache-skew-sphere-locus","declaration_gid":"D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

In any real three-dimensional inner-product space take sphere surfaces with distinct centers and a nondegenerate common circle, and any real k > 0. Let O be the internal ratio point of the centers, e the oriented unit axis and R the distance from O to any point of the common circle. The locus consists exactly of the points at distance R from O other than O + Re and O − Re. Every point of the common circle is realized.

The Lean hypotheses certify nondegeneracy using two distinct common points. Subtracting the squared-distance equations fixes the common axial height. At that height the equations fix the length of the orthogonal component. Two distinct common points force that length to be positive, and the orthogonal plane has dimension two. A positive-radius circle supplies two distinct common points in return. Membership of two distinct points on each sphere also forces both sphere radii to be positive.

After translation by O, the line–sphere quadratics give the two second roots. Their weighted mean is the parameter of reflection of the anchor in the plane through O perpendicular to the line. This preserves the radius, and skewness excludes every axial point.

For a target on the common circle choose the target as anchor and a skew direction perpendicular to its displacement from O with nonzero axial component. The reflection fixes the anchor while both second roots are distinct and nonzero. For a nonaxial target off the circle, use the line from a common-circle anchor to the target. Three choices of the anchor's component in the axis–target plane, each with nonzero perpendicular component, keep the line skew. Each possible tangency excludes at most one choice. The change in axial height makes the two surviving roots distinct.

## References

- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.InLocus`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.Skew`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.axisUnit`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.ratioPoint`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.result`
