# Unbounded interval counts for two active clock cells

## Abstract

Two fixed active rates admit infeasible point observations requiring arbitrarily many interval certificates.

**Definition 1.1 (A uniform finite cap for point observations).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.claim`

*Formalization.* `D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For z in [51/25,41/20] use the rate n response with coordinates f_n(z) and f_n(5z/4), where f_n(z) = z^n/4 - z^(-n) and n is 1 or 6. The fixed-z attainable set is the convex hull of zero and both responses. Set M = (5/4)^6 and consider the point (16,16M+y) for a real y. A certificate on a closed subinterval is a signed linear functional strictly smaller at every attainable mean there than at the point. The claim asks for a positive integer cap. Every such point outside all the fixed-z hulls and admitting some finite certificate cover would admit a cover by at most that many closed subintervals.

**Theorem 1.2 (An obstruction for each interval budget).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.result`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the coordinates (x,y-Mx), let H(s,f) be the height at x=16 of the chord through the slow vertex at s and the fast vertex at f. The slow x-coordinate is below 1 and the fast x-coordinate is above 16. The heights H(409/200,409/200) exceed both endpoint heights. Hence the diagonal height reaches a maximum at some interior zStar. Its derivative vanishes there. The derivative in the slow argument is strictly negative, so the derivative in the fast argument is positive.

Fix a positive budget N and take a short interval just to the right of zStar, of length radius. In this interval the fast-argument derivative is bounded below by some c > 0. The variation of the diagonal height from its maximum is at most c times radius divided by 4N. Place the observation strictly above that maximum by this positive quantity. At each fixed z the observation is strictly above its chord and fast ray. The chord's linear functional stays strict in an offset neighborhood, and compactness gives a finite cover by closed subintervals.

Place N+1 equally spaced points on the short interval. If at most N certified intervals cover it, two points a < b are in one interval with b-a at least radius/N. The mixed chord H(a,b) is above the observation by the fast-argument derivative bound. The fast ray at b is below it. Thus the observation is a convex combination of zero, the slow vertex at a, and the fast vertex at b. The common signed functional would be strictly smaller on each vertex, a contradiction.

The example fixes the two active rates, gain one and command spacing log(5/4). In offset time z=exp(T+u), where T and the radius of the offset window are the midpoint and half-width of the logarithmic endpoint interval. The separate zero vertex represents a dormant cell available to hold remaining mass. Matching this system to a prescribed prime window requires its rate, command and dormant-cell resources.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.claim`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/TwoActiveClockUnboundedCover.result`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/ClockOffsetHull](ClockOffsetHull.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/TwoActiveClockCertificateRefutation](TwoActiveClockCertificateRefutation.md)
