# The interior last-depth criterion for odd Nyman grids

## Abstract

An even derivative determines whether a prescribed interior last depth admits a singular grid.

**Theorem 1.1 (Classify singular odd grids ending at a prescribed interior depth).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth.singular_grid_ending_at_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth.singular_grid_ending_at_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Acknowledgement.* Frank W. J. Olver, Daniel W. Lozier, Ronald F. Boisvert, and Charles W. Clark, editors (2010). *NIST Digital Library of Mathematical Functions, Section 3.3: Interpolation*. URL: <https://dlmf.nist.gov/3.3>.

*Commentary.*

Let n be positive and even, and let b lie in (0, 1). For a grid of n+1 distinct positive depths with largest depth b, take the coefficient of degree n in the Lagrange polynomial interpolating the Nyman kernel at those depths. Some such grid has coefficient zero exactly when the order-n derivative of the kernel at b is strictly negative. If the derivative is nonnegative then every admissible grid has strictly positive coefficient of degree n.

The order-(n+1) derivative is negative on (0, 1), so the order-n derivative is strictly decreasing there. The interpolation coefficient mean-value theorem supplies a nonnegative coefficient whenever that derivative is nonnegative at b. For strict positivity, move the first depth a small distance to the right while keeping it below the second depth. The new coefficient is nonnegative, and the fixed-tail secant bound makes the original coefficient strictly larger.

If the order-n derivative is negative at b, continuity supplies an interval of negative derivative ending there. An equally spaced grid in the interval has negative coefficient by the mean-value theorem. Fix its tail. The confluent criterion would give positivity at every first depth if its limit were nonnegative. The negative grid therefore forces a negative limit and yields a singular grid with the same last depth b.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth.singular_grid_ending_at_iff`
- Dependency: [D5/S3/Analytic/Interpolation/UniformCoefficientBudget](../Interpolation/UniformCoefficientBudget.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth](NymanConfluentFirstDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples](PositiveMultiplicitySamples.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient](TranslatedSamplingCoefficient.md)
