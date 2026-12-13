# Sharp log curvature of the continued Cauchy compound

## Abstract

The exact curvature infimum and common closed-interval chord modulus of the continued Cauchy determinant.

**Theorem 1.1 (Positivity of the base fourth moment).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.compactMean_base_fourth_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.compactMean_base_fourth_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In every positive dimension the fourth power sum and squared Vandermonde are positive on the open ordered unit chamber. The chamber has positive volume, and the base normalizer is positive.

**Theorem 1.2 (Characterization of minimizing sequences).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_minimizing_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_minimizing_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quantitative curvature gap bounds the sum of squared reciprocal offsets. If the curvature tends to its floor, each offset vanishes and each outer coordinate deficit is bounded by the sum of its paired deficits. This forces both outer tuples to converge to the upper endpoint and the parameter to converge to zero. Conversely, the means in the curvature formula are jointly continuous in the two offset arrays near zero by compact domination on the closed unit cube. The paired score vanishes there and the Hessian is the base second power sum multiplied by twice the dimension over (N + m) squared. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711

**Theorem 1.3 (Strictly ordered recovery sequence).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_recovery`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take identical outer tuples whose coordinates are m minus a positive step times the distance in the index from k. The step is m/((k + 1)(n + 1)). Every tuple lies in the open ordered chamber, and the curvatures at the interior parameter zero converge to the evaluated floor.

**Theorem 1.4 (Exact curvature infimum).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_curvature_sInf`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_curvature_sInf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The strict pointwise gap gives a lower bound for the whole closed parameter interval and both open ordered chambers. The interior recovery sequence proves that every lower bound lies at or below k²(3k² − 1)/((4k² − 1)(N + m)²).

**Theorem 1.5 (Strict chords on the closed interval).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_strictConvexOn`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_strictConvexOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed ordered outer tuples, subtracting half the curvature floor times the parameter squared leaves a continuous function on the closed interval with strictly positive second derivative in its interior.

**Theorem 1.6 (Optimal common chord modulus).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_chordModulus_isGreatest`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_chordModulus_isGreatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any common modulus for weak chords makes the derivative of each shifted log kernel monotone. Its derivative at zero is therefore nonnegative, so the modulus is bounded by each recovery curvature and hence by their limit.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.compactMean_base_fourth_pos`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_chordModulus_isGreatest`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_curvature_sInf`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_minimizing_iff`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_recovery`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundSharpness.continuedCauchyCompound_strictConvexOn`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundCurvature](CauchyCompoundCurvature.md)
