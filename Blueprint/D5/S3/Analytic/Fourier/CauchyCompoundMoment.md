# Compact Cauchy compound and Vandermonde moments

## Abstract

Compactification of the continued Cauchy compound and the squared Vandermonde second moment.

**Theorem 1.1 (Exact second moment in equation (4)).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.integral_sqVandermonde_secondMoment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundMoment.integral_sqVandermonde_secondMoment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In every dimension k ≥ 1, integrating the sum of squared coordinates against the squared Vandermonde on [0,1]^k gives k(3k²−1)/(2(4k²−1)) times its mass. The sum of squares shifts one monomial exponent by two. Repeated exponents kill all interior shifts. The last shift contributes alone at k=1. In higher dimension the penultimate shift contributes with the sign of the transposition. Andréief's identity reduces the remaining integrals to Cauchy determinants.

**Theorem 1.2 (Ordered compact integral and positive normalization).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.continuedCauchyCompound_eq_compact`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundMoment.continuedCauchyCompound_eq_compact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For strictly increasing outer tuples in (0,m) and signed b in [−N,N], both offsets N−b+u and N+b+x are positive. Set M=N+m. The substitution y=M/(M+w) in each scalar half-line integral cancels the reciprocal squares against the Jacobian. Andréief then contracts the determinant on the bounded interval, and the finite Cauchy identity gives the two outer Vandermondes and the squared inner Vandermonde with its reciprocal-product tilt. The outer factor is M raised to −k². Sorting the unit cube into permutation chambers cancels the factorial. The tilted density is positive throughout the nonempty open ordered chamber, so its mass is positive. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711

**Theorem 1.3 (Normalized second moment on the ordered chamber).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.ordered_sqVandermonde_secondMoment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundMoment.ordered_sqVandermonde_secondMoment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The mass and the second-moment integral are symmetric in the coordinates. Both cube integrals equal k! times their ordered-chamber integrals. Dividing by the positive ordered mass transfers equation (4) to the normalized law.

**Theorem 1.4 (Continuous association of the ordered squared Vandermonde law).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.ordered_sqVandermonde_association`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundMoment.ordered_sqVandermonde_association` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of squared positive-part gaps defines a continuous density on the whole unit cube. Each pair of gaps obeys the lattice inequality. In the crossed positive case the gain is the product of the two endpoint differences. Multiplying the pair inequalities and applying continuous FKG gives association for nonnegative increasing observables continuous on the closed cube. The density vanishes outside the ordering region and equals the squared Vandermonde in the open chamber. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711

**Theorem 1.5 (Power sums under the compact Cauchy tilt).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.continuedCauchyCompound_powerSum_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundMoment.continuedCauchyCompound_powerSum_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Cauchy parameter bounds give positive denominators throughout the closed unit cube, including for b at either endpoint. For each paired reciprocal factor the sum of the two coefficients is nonnegative. This implies coordinatewise monotonicity even when one coefficient is negative. Ordered Vandermonde association and positivity of both masses then give the power-sum comparison for every natural exponent, including two and four.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.continuedCauchyCompound_eq_compact`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.continuedCauchyCompound_powerSum_comparison`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.integral_sqVandermonde_secondMoment`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.ordered_sqVandermonde_association`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundMoment.ordered_sqVandermonde_secondMoment`
- Dependency: [D5/S3/Analytic/Andreief](../Andreief.md)
- Dependency: [D5/S3/Arith/Lattices/HilbertSmith/CauchyDeterminant](../../Arith/Lattices/HilbertSmith/CauchyDeterminant.md)
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice](../../Combinatorics/Poset/OrderPolytope/CubicalSlice.md)
