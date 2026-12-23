# Exact margin of the cyclic six-axis family

## Abstract

The sharp squared projection margin for the cyclic six-axis family on the whole real sphere.

**Definition 1.1 (The signed cyclic axes).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.axis`

*Formalization.* `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.axis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real parameter r, use (1,r,0), (1,-r,0), (0,1,r), (0,1,-r), (r,0,1), and (-r,0,1), in this order. Each has squared Euclidean norm 1+r squared. The parameter r=2 gives the axes of Chapter 9 of Quantum Geometry.

**Definition 1.2 (The squared projection score).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.score`

*Formalization.* `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.score` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the absolute coordinates (a,b,c) of any vector, put M=max(a+rb,b+rc,c+ra). The score is M squared divided by 1+r squared.

**Theorem 1.3 (The score is the largest squared normalized projection).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.score_isGreatest`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.score_isGreatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every r at least zero and every vector in real Euclidean three-space, the score equals one of the six squared inner products with the normalized axes and bounds all six from above. Each signed pair reduces to the square of its absolute-coordinate linear form. Dividing by the common squared axis norm gives the score. For every negative r the formula for the score fails to bound the projections at (1,1,1), where the second axis has a larger squared projection.

**Definition 1.4 (The exact margin formula).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.margin`

*Formalization.* `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.margin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write N=r squared+(r-1) squared. Take the lesser of the diagonal value with numerator (1+r) squared and denominator 3 times (1+r squared), and the plane value with numerator r to the fourth and denominator (1+r squared) times N. For r at least one these are the scores of the two orbits.

**Definition 1.5 (The diagonal orbit).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.Diagonal`

*Formalization.* `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.Diagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The three absolute coordinates are equal. On the unit sphere this gives the eight independent sign choices in (1,1,1) divided by the square root of 3.

**Definition 1.6 (The plane orbit).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.Plane`

*Formalization.* `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.Plane` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The absolute coordinates are a cyclic rotation of (r,r-1,0) divided by the square root of N. For r>1 this gives twelve directions, obtained by signing the two nonzero coordinates independently. At r=1 the orbit consists of the six signed coordinate directions. For r<1 the plane orbit is empty because its second prescribed absolute coordinate is negative.

**Theorem 1.7 (Both candidates are realized on the sphere).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.orbit_witnesses`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.orbit_witnesses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each r at least one, the positive diagonal representative and the nonnegative plane representative are unit vectors. Their scores are the respective diagonal and plane values, even when the orbit does not attain the minimum. The plane witness requires r at least one because the orbit is empty below one.

**Theorem 1.8 (The minimum and all attaining directions).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.exact_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.exact_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real r at least one the stated margin is the attained minimum over the whole unit sphere. Below the golden ratio the margin takes the plane value and equality holds exactly on the plane orbit. Above the golden ratio it takes the diagonal value and equality holds exactly on the diagonal orbit. The values agree at the golden ratio and both orbits attain the minimum there. Below one the plane orbit is empty, so the asserted equality classification would contradict attainment.

Divide the absolute coordinates of a unit vector by their positive maximum form M. The scaled point lies where all three cyclic forms are at most one. Rotate the least coordinate to the third slot, call it c, and let t=1-(1+r)c. If t is zero the point is the common diagonal vertex. Otherwise the point is a convex combination of the diagonal vertex and the plane point ((a-c)/t,(b-c)/t,0), with plane weight t. The squared Euclidean norm is strictly below the same combination of squared norms whenever both weights are positive, since the two points have distinct third coordinates.

On the plane the constraints give a in [0,1/r] and b in [0,(1-a)/r]. The deficit between the squared norm at the upper endpoint a=1/r and the squared upper envelope at a is the product of (1/r-a) and ((1+1/r squared)a+(r-1) squared/r cubed). Thus equality in the plane requires the upper endpoint with b=(1-a)/r, or the other endpoint when r=1, which is in the same cyclic orbit. Undoing the scaling gives the two stated unit directions. Clearing positive denominators in the two candidate scores reduces their order to the sign of (r squared-r-1)(r squared-r+1). The second factor is positive and the first switches sign at the golden ratio on this domain.

For Chapter 9, set r=2. The axes agree in order with the rational six axes, and 2 is above the golden ratio. Substituting into the diagonal branch gives 9/15, or three fifths, with equality exactly at the eight signed unit diagonals.

**Theorem 1.9 (Strict monotonicity and the unique maximum).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.golden_ratio_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.golden_ratio_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The margin strictly increases from 1 through the golden ratio and strictly decreases from the golden ratio onward. Its value there is (5+2 times the square root of 5)/15, strictly greater than the margin at every other r at least one. On the plane branch, set s=1/r. The reciprocal is 1+(1-s(1-s)) squared, which strictly decreases as r increases to the golden ratio, since s stays above one half. On the diagonal branch, the ratio (1+r) squared/(1+r squared) strictly decreases for r greater than one.

For the classical antipodal six-axis icosahedral covering, see Fowler, Tarnai and Gáspár, From circle packing to covering on a sphere with antipodal constraints, DOI 10.1098/rspa.2002.0990. The real-parameter score and equality classification above describe the specified cyclic family.

**Theorem 1.10 (The strict 45-degree covering interval).**

Lean statement: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.strict_cap_cover_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.strict_cap_cover_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For r at least one, every real unit vector has squared projection strictly greater than one half onto some normalized axis exactly when r is strictly between 1 and 2 plus the square root of 3. Both candidate scores must exceed one half. The plane inequality is equivalent to r>1 and the diagonal inequality to r<2+the square root of 3. Since the minimum is attained, equality at either endpoint leaves an uncovered direction. The same interval cannot describe coverage on the whole real line. For example, r=-2 swaps the axes in each signed pair at r=2, so it gives the same cover.

## References

- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.Diagonal`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.Plane`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.axis`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.exact_margin`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.golden_ratio_optimum`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.margin`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.orbit_witnesses`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.score`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.score_isGreatest`
- Truth anchor: `D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin.strict_cap_cover_iff`
- Dependency: [D5/S3/Geometry/Orthogonality/RationalSixAxisCover](RationalSixAxisCover.md)
