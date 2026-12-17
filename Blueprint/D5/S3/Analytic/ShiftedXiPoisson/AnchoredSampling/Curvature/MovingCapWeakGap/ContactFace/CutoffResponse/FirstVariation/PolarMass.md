# Differentiating a weighted polar sublevel

## Abstract

Differentiating a weighted polar sublevel

**Theorem 1.1 (Differentiating a weighted polar sublevel).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/PolarMass.fixed_interval_polar_mass_hasFDerivAt`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/PolarMass.fixed_interval_polar_mass_hasFDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substitute r=Ru in each radial slice, where R is its implicit endpoint and u ranges over [0,1]. The transformed density includes the polar Jacobian and the factor from the interval substitution.

The mixed weight at contact is proportional to u sin θ, whose zero set has measure zero. Smooth dependence of the signed mixed weight and the remaining factors on a compact sample region provides a common integrable bound. Differentiation gives the integral of the product derivative with the sign of the base mixed weight.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/PolarMass.fixed_interval_polar_mass_hasFDerivAt`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/RadialSublevel](RadialSublevel.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference](../FixedReference.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell](../PolarShell.md)
