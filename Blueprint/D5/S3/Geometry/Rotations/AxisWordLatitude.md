# Latitude bands for prescribed rotation words

## Abstract

Exact state reachability for a chronological list of full axis circles.

**Definition 1.1 (Chronological reachability).**

Lean statement: `D5/S3/Geometry/Rotations/AxisWordLatitude.Reachable`

*Formalization.* `D5/S3/Geometry/Rotations/AxisWordLatitude.Reachable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A word with no axes reaches exactly its input. For a first axis and a remaining list, apply an actual orthogonal isometric equivalence of determinant one fixing the first axis, then apply the remaining list to the result. Identity is available at every slot.

**Definition 1.2 (Angular links).**

Lean statement: `D5/S3/Geometry/Rotations/AxisWordLatitude.links`

*Formalization.* `D5/S3/Geometry/Rotations/AxisWordLatitude.links` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lists of axes and links have the same length. The first link is the angle from the input to the first axis. Each subsequent link is the angle between consecutive axes. On the unit sphere the angle is arccosine of the inner product.

**Definition 1.3 (Interval update).**

Lean statement: `D5/S3/Geometry/Rotations/AxisWordLatitude.advance`

*Formalization.* `D5/S3/Geometry/Rotations/AxisWordLatitude.advance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given current lower and upper endpoints L and U, and next angular link d, the new lower endpoint is max(0, L − d, d − U). The new upper endpoint is min(π, U + d, 2π − L − d).

**Definition 1.4 (Interval recurrence).**

Lean statement: `D5/S3/Geometry/Rotations/AxisWordLatitude.latitudeBand`

*Formalization.* `D5/S3/Geometry/Rotations/AxisWordLatitude.latitudeBand` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Starting from (0, 0), process the links in order by the interval update. After the first link the interval is the singleton at the initial colatitude.

**Definition 1.5 (Folded interval).**

Lean statement: `D5/S3/Geometry/Rotations/AxisWordLatitude.foldedBand`

*Formalization.* `D5/S3/Geometry/Rotations/AxisWordLatitude.foldedBand` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Replace each link s by b = min(s, π − s). Let S be the sum of these b values and M their maximum, with maximum zero for the empty list. Put A = max(0, 2M − S) and B = min(π, S). Use [A, B] when the number of links strictly above π/2 is even, and [π − B, π − A] when it is odd.

**Theorem 1.6 (Exact reachable colatitudes).**

Lean statement: `D5/S3/Geometry/Rotations/AxisWordLatitude.prescribed_axis_word`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/AxisWordLatitude.prescribed_axis_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Acknowledgement.* M. Hamada (2014). *The minimum number of rotations about two axes for constructing an arbitrarily fixed rotation*. DOI: [10.1098/rsos.140145](https://doi.org/10.1098/rsos.140145). URL: <https://arxiv.org/pdf/1401.0153v2>.

*Acknowledgement.* M. Kapovich and J. J. Millson (1997). *Hodge Theory and the Art of Paper Folding*. URL: <https://ems.press/content/serial-article-files/40630>.

*Commentary.*

For a unit input and a chronological list of unit axes, the recurrence and folded formula give the same ordered endpoint pair. Measure colatitude from the final axis, or from the input for the empty word. A unit target is reachable exactly when its colatitude lies in the closed interval. The lower endpoint is at most the upper endpoint, and every latitude in the interval has a reachable unit representative. This includes both endpoints, polar targets, and repeated, parallel or antipodal consecutive axes.

Equal-latitude transitivity of the full axis circle permits the last rotation once a point with the correct colatitude is reached. For consecutive axes at angle d, the preceding colatitude r and new colatitude t must satisfy the three triangle inequalities and d + r + t ≤ 2π. The triangle insertion construction from the rank-three cycle feasibility proof realizes them for the given pair of axes. Intersecting the allowed preceding latitudes with the previous band gives the interval update.

For short links, the update adds the new link to the sum and takes the maximum with it. The upper endpoint clips at π and the lower endpoint is the positive part of the largest link minus the sum of the others. Supplementing a link reflects the band, and band reflection commutes with each update. Two reflections cancel.

Two consecutive links of 30 degrees give the band from 0 to 60 degrees. Links of 10 and 50 degrees give the band from 40 to 60 degrees. Both lists can be realized on a great circle and have the same sum.

The full rank-three cycle theorem characterizes closed spherical side lengths by odd-subset inequalities for cycles of at least three edges. Here the triangle construction is applied directly, with two specified axes and one point to place at each step. The two-axis generation theorem allows arbitrary finite words and concerns operator equality. Hamada determines the shortest two-axis operator factorization. The band here addresses state transfer with an already specified list of axes.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/AxisWordLatitude.Reachable`
- Truth anchor: `D5/S3/Geometry/Rotations/AxisWordLatitude.advance`
- Truth anchor: `D5/S3/Geometry/Rotations/AxisWordLatitude.foldedBand`
- Truth anchor: `D5/S3/Geometry/Rotations/AxisWordLatitude.latitudeBand`
- Truth anchor: `D5/S3/Geometry/Rotations/AxisWordLatitude.links`
- Truth anchor: `D5/S3/Geometry/Rotations/AxisWordLatitude.prescribed_axis_word`
- Dependency: [D5/S3/Geometry/TwoAxisFiniteRotation](../TwoAxisFiniteRotation.md)
- Dependency: [D5/S3/QuadraticForms/CycleRankThreePsdCompletion](../../QuadraticForms/CycleRankThreePsdCompletion.md)
