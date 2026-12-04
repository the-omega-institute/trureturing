# The cubic correction at moving depth

## Abstract

A cubic gap mass and a quartic bound for the moving-depth resolvent

**Theorem 1.1 (The residual mass is bounded by the cube of the gap norm).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite vector of real gaps p, let S be the sum of squared gaps, Qₚ(u) the product of u²/(u²+pᵢ²), and H(u) = S − u²(1 − Qₚ(u)). On u > 0 the rational squeeze gives 0 ≤ H(u) ≤ S²/(u²+S). The cubic mass K(p) is 4/π times the integral of H over (0, ∞). The scaled Cauchy integral gives 0 ≤ K(p) ≤ 2 S √S.

**Theorem 1.2 (The cubic mass is a fractional moment).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_eq_fractional_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_eq_fractional_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty finite gap vector, let Y be the sum of pᵢ² Xᵢ for independent rate-one exponentials Xᵢ. Then K(p) = 8 E[Y^(3/2)]/(3 √π). At each positive u the Laplace product and E[Y] = S express H(u) as the expectation of Y − u²(1 − exp(−Y/u²)). That subtracted kernel is the integral of 1 − exp(−t/u²) over 0 ≤ t ≤ Y. Its integral over u > 0 is obtained by integrating √(π t) with respect to t.

**Theorem 1.3 (One simplex formula covers coincident squared gaps).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_eq_simplex_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_eq_simplex_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For L = n+1 gaps, set f(t) = max(t,0)^(n+3/2). The cubic mass equals twice the integral of the nth derivative of f at Σᵢwᵢpᵢ² over the barycentric simplex with coordinate volume of total mass 1/n!. Radial factorization gives a Gamma moment and a simplex moment. The Gamma recurrence identifies the coefficient with the iterated derivative. Squared knots may coincide or vanish.

**Theorem 1.4 (The cubic correction leaves a quartic error).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubic_quartic_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubic_quartic_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the mixed-rate kernel at a > 0 with natural exponent m and L = n+1 real gaps. Let Cⱼ be the jth signed remainder at zero spectral argument and Jⱼ its half-line mass with prefactor 4/π. With the quadratic defect F, set G = J_(L+1)(a) S − F. Then 0 ≤ C_(L+1)(a) K(p) − G ≤ J_(L+2)(a) S². The remainder recurrence expresses this difference as the integral of H(u) u² times the next remainder, with prefactor 4/π. The pointwise inequality H(u) u² ≤ S² gives the bound.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_bound`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_eq_fractional_moment`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubicGapMass_eq_simplex_integral`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect.cubic_quartic_bound`
- Dependency: [D5/S3/Analytic/HypergeometricShiftTuran/Defs](../HypergeometricShiftTuran/Defs.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass](NymanSimplexGapMass.md)
