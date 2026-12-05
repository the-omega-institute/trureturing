# Transfer from the centered formula to positive windows

## Abstract

Transfer from the centered formula to positive windows

**Theorem 1.1 (Signed smoothing sharp positive window).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing.signed_smoothing_sharp_positive_window`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing.signed_smoothing_sharp_positive_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integrating the convolution over the window averages the mass of the translated half-open windows. Use the closed endpoint estimates and the unit mass of the kernel.

**Theorem 1.2 (Sharp positive window of integrated explicit formula).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing.sharp_positive_window_of_integrated_explicit_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing.sharp_positive_window_of_integrated_explicit_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The centered cosine identity supplies the exact convolution density. The error relative to the sharp positive window is bounded by a kernel-dependent constant times log(2 + T).

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing.sharp_positive_window_of_integrated_explicit_formula`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing.signed_smoothing_sharp_positive_window`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount](ActualZeroOccurrenceCount.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/CenteredCosine](CenteredCosine.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/EndpointTransfer](EndpointTransfer.md)
