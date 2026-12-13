# Absolute expansion through cubic order at the radial threshold

## Abstract

Common cubic correction of the two depth infima

**Theorem 1.1 (The anti-diagonal and joint infima have the same cubic coefficient).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CubicDepthInfima.cubic_depth_infima`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CubicDepthInfima.cubic_depth_infima` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be a real root of N(c)=40−76c+53c²−24c³ and take weights (1,0,t⁵). Write I_g(t) for the infimum of the cap-normalized directional Hessian over depths 0<u<v≤1 at direction (−1,1)/√2. Write I(t) for the infimum over the same depths and all Euclidean unit directions.

Let a(m)=anchorScaleCoefficient(ρ,m), d(m)=radialCoefficient(ρ,ρ,m), b(m)=leadingGap(ρ,m), and f(m)=diagonalCurvature(ρ,m). There exists z>0 minimizing F(y)=(a(1)+d(1))y²+b(1)/y³ over y>0. Write P=F(z). For either J=I_g or J=I, the quotient (J(t)−f(1)−t²P)/t³ tends to −z³(a′(1)+d′(1))−b′(1)/z² as t decreases to zero.

On localized depth paths, the anchor gap coefficient depends smoothly on the squared half-gap. In the regularized outer Hessian the linear half-gap term of the residue cancels against the gradient term. These identities leave only mean derivatives at cubic order. For the restricted approximate minimizer, the mean deficit is at least the half-gap, which bounds the leading coefficient below by P. The boundary recovery path has coefficient P exactly. Their cubic limits agree, and the fourth-order bound for the difference transfers the expansion to I(t).

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CubicDepthInfima.cubic_depth_infima`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization](FiniteScaleWeakGapLocalization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap](FixedCapWeakGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/GlobalDirectionGain](GlobalDirectionGain.md)
