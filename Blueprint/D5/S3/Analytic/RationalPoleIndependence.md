# Rational-function independence from pole orders

## Abstract

A prioritized pole criterion for linear independence of rational functions.

**Theorem 1.1 (Distinct local pole orders separate a rational family).**

Lean statement: `D5/S3/Analytic/RationalPoleIndependence.linearIndependent_of_poles`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/RationalPoleIndependence.linearIndependent_of_poles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assign each rational function a finite pole, its positive order and a priority. At that pole, a different function of equal or lower priority has either the same pole with lower order or is regular there.

In a nonzero finite relation, choose a summand with maximal priority among those with nonzero coefficients. At its assigned point the adic valuation has a strict maximum, since a nonzero scalar does not change the valuation. The valuation of the sum then equals the nonzero maximum, which contradicts a zero sum.

For integrated radiation observations, put the delayed weights above the asymptotic weights in priority, and order the delayed weights at each time by derivative order. The two asymptotic weights are assigned the point zero with pole orders five and three. [Integrated stress experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3386)

## References

- Truth anchor: `D5/S3/Analytic/RationalPoleIndependence.linearIndependent_of_poles`
