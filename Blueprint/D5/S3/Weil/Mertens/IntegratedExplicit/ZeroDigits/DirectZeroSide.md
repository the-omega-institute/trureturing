# Direct explicit-formula limit for inclusive zero digits

## Abstract

Direct explicit-formula limit for inclusive zero digits

The frozen classical riemannHypothesis in D5.S3.Zeros.GRH supplies the frequency and reciprocal-square coefficient reductions in the restricted cosine test. The test pairs the integrated explicit formula below the first prime frequency.

The direct prime limit primeLeading_complete_decade_limit uses the same centered complete-decade moment. Its coefficient is -M_d/log(10), so the first-order coefficients are opposites as asked in Hyman, arXiv:2612.00674v1, section 6.1, item 3. Here M_d is ((d+1) log(d+1) - d log(d) - (10/9) log(10))/9.

**Theorem 1.1 (Inclusive analytic zero digit count eq measure).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide.inclusiveAnalyticZeroDigitCount_eq_measure`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide.inclusiveAnalyticZeroDigitCount_eq_measure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The digit count is the measure of the closed prefix intersected with the digit set on the positive analytic-order occurrence type.

**Theorem 1.2 (Actual zero decimal limit from integrated explicit formula).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide.actual_zero_decimal_limit_from_integrated_explicit_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide.actual_zero_decimal_limit_from_integrated_explicit_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural digit from 1 through 9, at T = 10^K the inclusive proportion of positive zero ordinates, centered by 1/9 and multiplied by K, tends to M_d/log(10). The proof specializes the normalized autocorrelation and uses the inclusive occurrence count.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide.actual_zero_decimal_limit_from_integrated_explicit_formula`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide.inclusiveAnalyticZeroDigitCount_eq_measure`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/AnalyticOccurrenceWindow](AnalyticOccurrenceWindow.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/InclusiveDigitLimit](InclusiveDigitLimit.md)
