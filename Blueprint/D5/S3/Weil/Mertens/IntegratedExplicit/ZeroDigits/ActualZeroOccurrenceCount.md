# Counting measures for the actual zero ordinates

## Abstract

Counting measures for the actual zero ordinates

**Theorem 1.1 (Ordinate measure closed bound).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.ordinateMeasure_closed_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.ordinateMeasure_closed_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cover the closed endpoint neighborhood by unit windows. The repository local zero-count theorem controls signed occurrences in each window. Closed neighborhoods include boundary atoms.

**Theorem 1.2 (Positive ordinate measure closed bound).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.positiveOrdinateMeasure_closed_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.positiveOrdinateMeasure_closed_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restricting to positive ordinates preserves the logarithmic closed-neighborhood bound, including radius zero.

**Theorem 1.3 (Positive ordinate measure inclusive cutoff).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.positiveOrdinateMeasure_inclusive_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.positiveOrdinateMeasure_inclusive_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The half-open positive prefix and its upper atom give the repository inclusive count. The lowest actual nontrivial ordinate in absolute value exceeds ten.

**Theorem 1.4 (Centered ordinate measure frequency kernel).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.centered_ordinateMeasure_frequencyKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.centered_ordinateMeasure_frequencyKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized cosine kernel is the unnormalized real transform divided by 2π. The factor of two in the restricted identity gives the coefficient 1/π for the half-line integral.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.centered_ordinateMeasure_frequencyKernel`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.ordinateMeasure_closed_bound`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.positiveOrdinateMeasure_closed_bound`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount.positiveOrdinateMeasure_inclusive_cutoff`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/CenteredCosine](CenteredCosine.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/EndpointTransfer](EndpointTransfer.md)
- Dependency: [D5/S3/Weil/ZetaRvm/NcountWindow](../../../ZetaRvm/NcountWindow.md)
