# Discrete Dirichlet profile for a constant source

## Abstract

The finite interval with absorbing endpoints has a quadratic occupation potential.

**Theorem 1.1 (Unique quadratic solution on the interval).**

Lean statement: `D5/S3/Geometry/Lorentz/DirichletExitBudget.exit_profile_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/DirichletExitBudget.exit_profile_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix two endpoint values at zero and a constant second difference on the intervening integer sites. The value at each site is the constant source times the product of that site's distances from the endpoints. Subtract this quadratic from any solution. The remaining second difference is zero, so the residual is linear. The endpoint values make it vanish.

For a symmetric walk with two absorbing endpoints, a unit source measures the expected total number of transient visits before absorption, including the starting site. The repeated scattering replay uses this profile for the cumulative two-step rotor coherence. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1982

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/DirichletExitBudget.exit_profile_iff`
