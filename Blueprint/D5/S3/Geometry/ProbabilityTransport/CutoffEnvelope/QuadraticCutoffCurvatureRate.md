# One-sided curvature at the quadratic removal cutoff

## Abstract

One-sided power density limits determine the leading excess curvature at the transition.

**Theorem 1.1 (The curvature correction determined by the cutoff density orders).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureRate.quadratic_cutoff_boundary_curvature_power`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureRate.quadratic_cutoff_boundary_curvature_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H be the fixed-budget envelope of the readout −x² on [−1,1] for continuous nonnegative cap density f. The upper cutoff r is interior, B is the cap mass of (r,1], and b = 1−r.

Suppose f(−1+t)/t^(pL−1) and f(r+t)/t^(pR−1) tend to positive numbers cL and cR as t decreases to zero. Continuity forces pL,pR ≥ 1, since for an exponent below one the corresponding ratio is a bounded density multiplied by a positive power of t.

Let p = max(pL,pR) and let s be the sum of (ci/pi)^(−1/pi) over the sides with pi = p. For sufficiently small positive t, H has an ordinary second derivative at b−t. The quotient (H″(b−t)−B/2)/t^(p−1) tends to (r+1)p s^(−p).

The two qualifying cutoffs have equal transferred mass m. At a cutoff on side i, the density is asymptotic to pi(ci/pi)^(1/pi)m^(1−1/pi). The interior curvature formula takes the reciprocal of the sum of the two reciprocal densities and multiplies it by the cutoff separation. The separation tends to r+1 and only pi=p contributes to the normalized reciprocal sum. The common-mass rate then gives the stated curvature.

At r = 0, the density x² gives leading excess curvature t², while the tied-exponent density (1+x)|x| gives leading excess curvature t/4.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffCurvatureRate.quadratic_cutoff_boundary_curvature_power`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffPowerRemainder](QuadraticCutoffPowerRemainder.md)
