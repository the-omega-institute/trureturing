# Flux for a singular integrating factor

## Abstract

A divergent integrating factor gives zero downstream flux and exact branch mass.

**Theorem 1.1 (Zero endpoint flux and exact mass).**

Lean statement: `D5/S3/Analysis/SingularIntegratingFactor.branch_flux_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/SingularIntegratingFactor.branch_flux_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On an open finite interval a measurable integrating factor is positive and nondecreasing. Its derivative equals the factor times the nonnegative rate, and it diverges at the downstream endpoint. For a nonnegative constant source, the flux is the source times the upstream integral of this weight divided by the current weight.

The flux is nonnegative and bounded by the source times the distance from the upstream endpoint. To obtain zero downstream flux, split the numerator at an interior point near that endpoint. The earlier contribution is a fixed finite number divided by a divergent weight. The later contribution is bounded by the source times the remaining short interval length.

The quotient rule yields the source minus the rate times the flux. Subtracting the flux from the linear source primitive gives a continuous function with nonnegative derivative, so that derivative is integrable and its integral is exactly the source times the interval length.

The planar radiation lapse experiment uses this law on each oriented nonzero sign interval. Its damping rate is the trace derivative coefficient divided by the absolute drift speed. The analytic viscosity and periodic gluing arguments supply the branch structure. [Planar radiation lapse](https://github.com/the-omega-institute/trureturing-experiments/issues/2731)

## References

- Truth anchor: `D5/S3/Analysis/SingularIntegratingFactor.branch_flux_mass`
