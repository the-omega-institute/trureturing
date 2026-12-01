# Single-zero Poisson deficit

## Abstract

Single-zero localization for the small-damping Poisson integral

**Theorem 1.1 (Uniform limit of the rescaled single-zero integral).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit.poisson_deficit_localization`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit.poisson_deficit_localization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive Poisson width a, a real ordinate γ and a natural multiplicity m. At scale h > 0, integrate the deficit 1 − (1 − r / (1 + ((t − γ) / h)²))ᵐ against Pₐ(t). The integral divided by h converges uniformly for depths r in [0, 1] to Pₐ(γ) times the unweighted deficit mass at that depth.

The affine change of variables makes the deficit independent of h. Bernoulli's inequality bounds its absolute value by m / (1 + u²). Multiplying this majorant by |Pₐ(γ + hu) − Pₐ(γ)| gives a single integrable error independent of r, whose integral tends to zero by dominated convergence. The bound includes m = 0 and r = 0. The limit fixes a, γ and m.

**Theorem 1.2 (Exact mass at full depth).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit.endpoint_deficit_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit.endpoint_deficit_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At r = 1 the unweighted integral equals 2πm times the central binomial coefficient normalized by 4ᵐ. The substitution u = tan θ turns the integrand with its Jacobian into a finite sum of even sine powers. The even sine moment and the recurrence for normalized central binomial coefficients give the stated sum.

For the height-ε quotient from Quantum Geometry, appendix M, the scale is h = 2ε. The contribution of one signed ordinate to the coefficient of ε is 4πm times its normalized central binomial coefficient and Pₐ(γ). Finite overlap and infinite-tail estimates are needed for the coefficient of the complete product.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit.endpoint_deficit_mass`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit.poisson_deficit_localization`
- Dependency: [D5/S3/Analytic/OriginalHalfBinomialIntegral](../OriginalHalfBinomialIntegral.md)
