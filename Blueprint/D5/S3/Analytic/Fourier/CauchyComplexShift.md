# Complex shifted Cauchy integral

## Abstract

The literal complex shifted Cauchy kernel on the principal slit.

**Theorem 1.1 (Absolute integrability on the half-line).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The offsets are a = u + δ and b = d + x − δ. If both belong to the principal slit, adding any nonnegative real w leaves them in the slit. The reciprocal product is continuous on each compact subinterval of the closed half-line. Eventually both denominator norms are at least w/2, giving the integrable majorant 4/w².

**Theorem 1.2 (Logarithmic evaluation and coincidence).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_eq_log`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_eq_log` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For offsets a = u + δ and b = d + x − δ in the principal slit, the integral equals (Log b − Log a)/(b − a) when a and b differ. The logarithmic primitive tends to zero at infinity by factoring out the positive real integration variable in each logarithm. At coincidence the reciprocal primitive gives the value 1/a. https://github.com/the-omega-institute/trureturing-books/issues/10388#issuecomment-7683879136

**Theorem 1.3 (Removable coincidence).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_continuousAt`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_continuousAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At coincidence, the derivative in the complex shift of the logarithm difference is −2/a. The difference of the offsets has slope −2, so the quotient tends to 1/a. Away from coincidence, continuity follows from continuity of the principal logarithm on the slit.

**Theorem 1.4 (Exact agreement with the real kernel).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_ofReal`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_ofReal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With d = 2N and real inward displacement δ, the complex scalar integral equals the complex inclusion of the existing real continued Cauchy integral with b = N − δ as a Bochner integral identity. Both integrals converge when the two offsets lie in the principal slit. The real inclusion preserves the reciprocal factors.

**Theorem 1.5 (One-sided scalar limits and signed jump).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_banks_ae`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_banks_ae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If 2N + x + t > 0, the scalar kernel has upper and lower limits at δ = −t for almost every u in (0,m). The second offset tends to this positive real number, where the principal logarithm is continuous. For u < t, the logarithm of u + δ has respective arguments +π and −π. Its negative sign in the numerator gives the upper-minus-lower jump −2πi/(2N + x − u + 2t) on (0,t). For u > t both limits equal the real continued kernel. The value zero assigned to each bank at u = t is valid for the almost-everywhere statement because the singleton has Lebesgue measure zero. In the physical window, N > 0, t > 0 and x ∈ [0,m] imply the positive second offset, so the same formula applies directly. https://github.com/the-omega-institute/trureturing-books/issues/10388#issuecomment-7683879136

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_banks_ae`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_continuousAt`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_eq_log`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_integrable`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyComplexShift.shiftedCauchy_ofReal`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundMoment](CauchyCompoundMoment.md)
