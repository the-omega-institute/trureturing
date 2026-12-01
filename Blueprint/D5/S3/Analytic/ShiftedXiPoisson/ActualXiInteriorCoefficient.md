# The actual zero coefficient

## Abstract

First-order interior Poisson energy of the actual shifted xi quotient

**Theorem 1.1 (Interior Poisson energy asymptotics).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient.shifted_xi_interior_energy_first_order`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient.shifted_xi_interior_energy_first_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ξ be the entire completed zeta function and let Bε(z) be the quotient ξ(1/2−ε−iz) / ξ(1/2+ε−iz). Fix a strictly positive Poisson width a, with Pₐ(t) = a / (π(t²+a²)). The distinct actual nontrivial zeros have signed ordinates γₙ and analytic multiplicities mₙ. Set b(m) = binom(2m,m) / 4^m.

As ε decreases to zero through positive values, the integral of |1−Bε(t+iε)|² against Pₐ(t) dt, divided by ε, tends to 4π times the sum of mₙ(1−b(mₙ))Pₐ(γₙ). Both signs of the ordinates are included and the series converges.

The critical-line theorem and distinct zero enumeration give distinct real ordinates. The weighted reciprocal-square estimate gives summability of the Poisson masses. Group the actual product over finite multiplicity fibers and apply first-order Poisson localization at scale 2ε and depth one. The endpoint mass of a multiplicity-m factor is 2πm b(m).

At positive height, the shifted quotient becomes ξ(1/2+a) divided by ξ(1/2+a+2ε). Its linearized anchor contribution is four times the real logarithmic derivative at 1/2+a. Subtracting the normalized zero-resolvent formula at 1/2, where reflection gives a zero logarithmic derivative, identifies that real derivative with π times the sum of mₙPₐ(γₙ). The interior Poisson identity subtracts the product contribution, giving the stated coefficient.

The result uses the frozen classical critical-line theorem and retains analytic multiplicities. The norm comparison with the arithmetic Mellin approximant requires a separate estimate.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient.shifted_xi_interior_energy_first_order`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy](ActualShiftedXiEnergy.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitFirstOrder](ZeroDeficitFirstOrder.md)
- Dependency: [D5/S3/Zeros/Resolvent/ActualXiDictionary](../../Zeros/Resolvent/ActualXiDictionary.md)
- Dependency: [D5/S3/Zeros/Resolvent/XiNormalizedResolvent](../../Zeros/Resolvent/XiNormalizedResolvent.md)
