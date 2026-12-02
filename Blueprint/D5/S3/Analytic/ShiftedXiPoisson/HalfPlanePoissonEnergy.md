# Upper half-plane Poisson energy

## Abstract

Boundary energy under the upper half-plane Poisson measure

**Theorem 1.1 (The boundary squared distance to one).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy.cauchy_poisson_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy.cauchy_poisson_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sheldon Axler, Paul Bourdon, and Wade Ramey (2001). *Harmonic Function Theory*. URL: <https://www.axler.net/HFT.pdf#page=153>.

*Commentary.*

Let a be positive. Suppose f is holomorphic in the upper half-plane, continuous on its closure and bounded there by one in modulus. Against the centered Cauchy probability measure of scale a, the boundary integral of |1 − f(t)|² equals 2(1 − Re f(ia)) minus the boundary integral of 1 − |f(t)|².

For radii below one, the disk mean value formula computes the mean of f composed with the Cayley map. The normalized circle Haar measure pulls back to the Cauchy measure with density a / (π(t² + a²)). Bounded convergence sends the radii to one, and reflection preserves this measure. Expanding the squared distance then gives the stated identity.

Axler, Bourdon and Ramey, Harmonic Function Theory, second edition, Theorem 7.5, p. 148, gives the Poisson representation for bounded continuous harmonic functions on the closed half-space. In Quantum Geometry, appendix M, unit-modulus boundary values remove the last integral. Applying the formula to a completed zeta quotient requires its own analytic and boundary estimates.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy.cauchy_poisson_energy`
- Dependency: [D5/S3/Analytic/Characterizations/ShiftedHerglotzCriterion](../Characterizations/ShiftedHerglotzCriterion.md)
- Dependency: [D5/S3/Weil/Budget/FullCirclePrimalAttainment](../../Weil/Budget/FullCirclePrimalAttainment.md)
- Dependency: [D5/S3/Weil/TestFunctions/WhiteToHaarIdentity](../../Weil/TestFunctions/WhiteToHaarIdentity.md)
