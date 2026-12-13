# The two depth infima through fourth order at the radial threshold

## Abstract

Absolute fourth-order corrections of the two depth infima

**Theorem 1.1 (Absolute fourth-order coefficients at the radial threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/QuarticDepthInfima.quartic_depth_infima`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/QuarticDepthInfima.quartic_depth_infima` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be a real root of N(c)=40−76c+53c²−24c³ and take weights (1,0,t⁵). Write I_g(t) for the infimum over depths 0<u<v≤1 in the Euclidean unit direction (−1,1)/√2. Write I(t) for the infimum over the same depths and all Euclidean unit directions. Both use the cap-normalized Hessian.

Let a(m)=anchorScaleCoefficient(ρ,m), d(m)=radialCoefficient(ρ,ρ,m), b(m)=leadingGap(ρ,m), and f(m)=diagonalCurvature(ρ,m). The scalar profile F(r)=(a(1)+d(1))r²+b(1)/r³ has a positive minimizer z and minimum P. Set L=−z³(a′(1)+d′(1))−b′(1)/z² and K=−2d(1)z². Define G as the mean minus anti-diagonal Hessian at repeated depth 1 with weights (1,0,0).

Let S(t,r) be the smooth extension of the normalized anti-diagonal Hessian at depths (1−2tr,1), obtained by subtracting f(1) and dividing by t². Put U(r)=∂ₜS(0,r) and V(r)=½∂ₜₜS(0,r). The limit of (J(t)−f(1)−t²P−t³L)/t⁴ as t decreases to zero is Q=V(z)−U′(z)²/(2F″(z)) for J=I_g and Q−K²/G for J=I. Here F″(z)=2(a(1)+d(1))+12b(1)/z⁵.

The exact anchor split and the regularized outer residue extend the normalized Hessian smoothly near the limiting depths. The derivative in the normalized mean deficit at fixed half-gap is 2zd(1)>0 there. Hence along localized paths moving to the depth boundary lowers the restricted objective. On that boundary the smooth stationary branch through z locally minimizes because F″(z)>0. Comparing it with t⁵-approximate minimizers of the full restricted infimum bounds the value error by t⁵. The second derivative of the optimized boundary value gives the correction to V(z), and the known relative directional gain gives the joint coefficient.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/QuarticDepthInfima.quartic_depth_infima`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CubicDepthInfima](CubicDepthInfima.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization](FiniteScaleWeakGapLocalization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap](FixedCapWeakGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/GlobalDirectionGain](GlobalDirectionGain.md)
