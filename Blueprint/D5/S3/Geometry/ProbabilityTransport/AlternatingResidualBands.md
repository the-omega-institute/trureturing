# A finite test for residuals with alternating signs

## Abstract

One signed extremum per bounded band and the first endpoint certify the uniform residual bound.

**Theorem 1.1 (The alternating-band tolerance criterion).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/AlternatingResidualBands.alternating_bands_uniform_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/AlternatingResidualBands.alternating_bands_uniform_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q be carried by the positive ray starting at the first cut and let g be Q-integrable. The residual at t integrates g(w) times the positive part of 1 − t/w. Take a finite nondecreasing sequence of cuts. The density has a prescribed weak sign almost everywhere in each open band and on the last open ray. Signs alternate between neighboring bands.

On every closed bounded band the residual is continuous and is convex for a nonnegative density or concave for a nonpositive density. The hinge at a cut is zero or affine on each band, so atoms at cuts have no sign constraint. Choose a minimizer for each nonnegative band and a maximizer for each nonpositive band, using the prescribed sign.

For every nonnegative tolerance, the absolute residual bound from the first cut onward is equivalent to the absolute test at the first cut, the negative of each chosen minimum bounded by the tolerance, and each chosen maximum bounded by the tolerance. The neighboring bands give opposite bounds at their shared cut. On the final ray the residual lies between zero and its value at the final cut.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/AlternatingResidualBands.alternating_bands_uniform_iff`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/SignedResidualTailCheck](SignedResidualTailCheck.md)
