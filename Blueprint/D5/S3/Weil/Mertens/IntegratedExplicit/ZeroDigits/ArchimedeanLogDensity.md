# The logarithmic density from the Archimedean term

## Abstract

The logarithmic density from the Archimedean term

**Theorem 1.1 (Exp cos log).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.exp_cos_log`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.exp_cos_log` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The half-line damped integral of (1 - cos(yu)) / u equals log(1 + y²) / 2. Differentiate under the integral and evaluate by the Laplace transform.

**Theorem 1.2 (Regular part integrable).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.regularPart_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.regularPart_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the singular reference at the origin using the exponential divided difference. The remaining function is integrable on the positive ray.

**Theorem 1.3 (Centered term exact).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.centeredTerm_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.centeredTerm_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The damped model extracts log(1 + y²) / 4 from the centered half-line integral.

**Theorem 1.4 (Formula density log limit).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.formulaDensity_log_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.formulaDensity_log_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cosine transform of the integrable regular part tends to zero. The normalized density equals log(y)/(2π) plus a constant and an error tending to zero.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.centeredTerm_exact`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.exp_cos_log`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.formulaDensity_log_limit`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ArchimedeanLogDensity.regularPart_integrable`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing](WindowSmoothing.md)
