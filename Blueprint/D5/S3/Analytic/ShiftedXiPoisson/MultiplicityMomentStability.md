# Logarithmic stability of Nyman multiplicity recovery

## Abstract

A higher moment bound gives a logarithmic inverse modulus for Nyman multiplicity recovery.

**Theorem 1.1 (Recovery in the first-moment weighted norm).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentStability.bounded_moment_coefficient_stability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentStability.bounded_moment_coefficient_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two probability distributions on the positive multiplicities, assume that the sum of their q-th moments is at most four, with integer q at least one. A uniform error at most δ in the full-line Nyman coefficient over the complete interval [0, 1] implies a first-moment weighted error bounded by a constant times (log(1/δ)) raised to 1 − q for every 0 < δ < 1. The constant depends only on q. The bound is uniform when q = 1 and tends to zero with δ when q is at least two.

The observation at zero controls the difference of first moments. The observed curves therefore bound the deficit difference at every depth by 2δ. The first moments give a second bound proportional to the depth. The geometric mean of these bounds, after division by depth and by the Abel square root, is a constant multiple of the arcsine kernel. That kernel has integral π. Abel composition then bounds the primitive of the weighted profile difference by a constant times the square root of δ.

Average the profile difference on a short interval ending at the evaluation point. The first moments control its variation and the weighted primitive controls the average. Unit total mass converts the profile near one into the power series of weight differences near zero. The Chebyshev endpoint derivative inequality bounds the low coefficients of a truncation from its sup norm on a fixed short interval. The discarded terms contribute an exponentially small error on that interval. Choose the number of recovered coefficients proportional to log(1/δ) at small tolerances, and bound the weighted tail directly by the q-th moments. At larger tolerances the weighted distance is bounded by four.

The estimate allows the two first moments to differ. It applies to abstract probability weights and uses the entire interval of observations. Any transfer to arithmetic zero multiplicities must verify the stated mass and moment hypotheses for the chosen weights.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/MultiplicityMomentStability.bounded_moment_coefficient_stability`
- Dependency: [D5/S3/Analytic/Interpolation/UniformCoefficientBudget](../Interpolation/UniformCoefficientBudget.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredMultiplicitySamples](AnchoredMultiplicitySamples.md)
