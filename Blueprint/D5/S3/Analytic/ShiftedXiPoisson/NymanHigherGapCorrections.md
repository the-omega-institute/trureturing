# Higher finite-gap corrections at moving depth

## Abstract

Exact higher finite-gap corrections at positive depth

**Theorem 1.1 (Integer and half-integer gap moments give all successive corrections).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections.higher_gap_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections.higher_gap_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive depth parameter a, a nonnegative integer exponent m, and a finite nonempty real gap vector p. Let Y = Σᵢpᵢ²Xᵢ for independent unit-rate exponentials Xᵢ, and set hₖ = E[Yᵏ]/k!. The scaled signed exponential Taylor remainder averaged over Y is Hₖ(u). It satisfies 0 ≤ Hₖ ≤ hₖ and u²(hₖ − Hₖ) = Hₖ₊₁ at positive u.

For k > 0, Taylor's integral remainder expresses hₖ − Hₖ as the expectation of the integral from 0 to Y of the Laplace deficit weighted by (Y − t)^(k−1)/(k−1)!. The half-line deficit integral is √(πt), and the beta integral gives the multiplier 2/Γ(k+3/2) after scaling. At k = 0 the half-line deficit gives the same formula directly.

Writing L for the number of gaps, let Aₖ be the half-line mass of Hₖ(u) times the mixed-rate remainder R_(L+k)(a,u²). Then A₀ is the original weighted resolvent integral. For every k, Aₖ equals hₖJ_(L+k)(a) minus the half-integer moment term times C_(L+k)(a), plus Aₖ₊₁. The latter lies between zero and hₖ₊₁J_(L+k+1)(a). The formulas allow zero and repeated squared gaps.

**Theorem 1.2 (The quartic and quintic terms leave a signed sixth-order remainder).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections.quartic_quintic_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections.quartic_quintic_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S = Σᵢpᵢ². The residual E after the cubic term is A₂. Its order-four term is (S² + Σᵢpᵢ⁴)J_(L+2)(a)/2. Independent distinct exponential coordinates have mixed moment one, while a single coordinate has second moment two.

The order-five term is −16C_(L+2)(a) E[Y^(5/2)]/(15√π). Subtracting both terms from E gives A₃, bounded between zero and h₃J_(L+3)(a). Applying these integral formulas to a root requires the pole balance at the same depth and a comparison with the corresponding truncated root.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections.higher_gap_recurrence`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections.quartic_quintic_correction`
- Dependency: [D5/S3/Analytic/HypergeometricShiftTuran/Defs](../HypergeometricShiftTuran/Defs.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect](NymanCubicGapDefect.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass](NymanSimplexGapMass.md)
