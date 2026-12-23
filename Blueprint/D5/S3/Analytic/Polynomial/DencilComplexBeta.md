# Dencil's complex beta decomposition

## Abstract

The complex Euler beta decomposition of Dencil's terminating polynomial on the slit plane.

Dencil's arXiv:2612.04540v1, Section 20.1, writes N = n−1 = m+1, t = α−1 and d = N/(N+t). The principal complex powers in the two unnormalized beta integrals extend to the plane slit along the nonpositive real ray.

**Definition 1.1 (First beta integral).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaLeft`

*Formalization.* `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaLeft` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integral of y^m(1−y)^(−t)(y+r)^t from 0 to 1, with real weight and principal complex power of y+r.

**Definition 1.2 (Second beta integral).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaRight`

*Formalization.* `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaRight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integral of y^m(1−y)^t(1+ry)^(−t) from 0 to 1, with real weight and principal complex power of 1+ry.

**Theorem 1.3 (Complex derivative of the first integral).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilComplexBeta.hasDerivAt_complexBetaLeft`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilComplexBeta.hasDerivAt_complexBetaLeft` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For t < 1, the derivative at every r in the slit plane is the integral of y^m(1−y)^(−t)t(y+r)^(t−1).

**Theorem 1.4 (Complex derivative of the second integral).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilComplexBeta.hasDerivAt_complexBetaRight`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilComplexBeta.hasDerivAt_complexBetaRight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For −1 < t, the derivative at every r in the slit plane is the integral of y^m(1−y)^t(−t)(1+ry)^(−t−1)y.

For each slit-plane point choose a closed disk contained in the slit plane. For y in [0,1], both y+r and 1+ry stay in the slit plane, including the endpoints. The principal powers and their parameter derivatives are continuous on the compact product of the disk and [0,1]. Their norms are bounded there by finite constants M and L, so the respective integrand and derivative have dominators M|y^m(1−y)^(±t)| and L|y^m(1−y)^(±t)|. The weights are integrable when their endpoint exponents exceed −1. The dominated parameter integral theorem therefore applies on the disk.

**Theorem 1.5 (Principal-power beta-density form).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaLeft_eq_principal`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaLeft_eq_principal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the slit plane the first integral equals the integral of y^(m+t)(1−y)^(−t)(1+r/y)^t from 0 to 1. The positive-real multiplier logarithm law applies for y in (0,1), giving the density form used in equation (20.2).

**Theorem 1.6 (Complex beta split).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilComplexBeta.eval_secondDerivative_neg_eq_complexBetaSplit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilComplexBeta.eval_secondDerivative_neg_eq_complexBetaSplit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd natural m, 0 < t < 1 and r in the slit plane, let C = Atd/B(1−t,N+t), where A is the source normalizer. The evaluation of the real second derivative polynomial mapped into ℂ at −r equals C/(1+r) times the difference of the first integral and r^(N+t) times the second integral. The power of r is principal. The identity theorem on the star-convex slit plane transports the real split at positive radii, which accumulate at r = 1.

**Theorem 1.7 (Radial integrals for the derivative and polynomial).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilComplexBeta.eval_radial_eq_complexBetaSplit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilComplexBeta.eval_radial_eq_complexBetaSplit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write the complex split as P″(−z) = C K(z). For r in the slit plane, −P′(−r) = A + r C ∫₀¹ K(sr) ds and P(−r) = 1 + r A + r² C ∫₀¹ (1−s)K(sr) ds. The fundamental theorem of calculus along the segment restores P(0) = 1 and P′(0) = −A. The split is used for 0 < s < 1, where sr stays in the slit plane. The two endpoints do not affect the integrals.

Dividing the first beta integral by B(N+t,1−t) and the second by B(N,1+t) gives the corresponding beta expectations. Separating the radial integrals into the normalized kernels of Section 20.1 and relating their products to the finite correlations in equation (20.3) require further proofs.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaLeft`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaLeft_eq_principal`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilComplexBeta.complexBetaRight`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilComplexBeta.eval_radial_eq_complexBetaSplit`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilComplexBeta.eval_secondDerivative_neg_eq_complexBetaSplit`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilComplexBeta.hasDerivAt_complexBetaLeft`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilComplexBeta.hasDerivAt_complexBetaRight`
- Dependency: [D5/S3/Analytic/Polynomial/DencilBetaIntegral](DencilBetaIntegral.md)
