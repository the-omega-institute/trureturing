# Exact golden rotation window gap

## Abstract

Consecutive Fibonacci displacements give the exact gap for returns to a closed golden rotation window.

**Definition 1.1 (Integer returns to a closed golden window).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap.goldenReturns`

*Formalization.* `D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap.goldenReturns` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An integer n returns to the window of start a and full width w if nφ − a has an integer translate in [0,w], where φ is the golden ratio.

**Theorem 1.2 (Sharp Fibonacci return gap).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap.golden_window_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap.golden_window_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural j and real a and w with φ⁻ʲ < w < φ^(1−j), each block of F(j+2) consecutive integers contains a return. Some pair of consecutive returns is exactly F(j+2) apart.

Consecutive Fibonacci steps supply signed rotation displacements, and Cassini’s identity gives an integer coordinate basis for testing shorter steps. The conclusion applies to an arbitrary window position under the strict full-width bounds.

## References

- Truth anchor: `D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap.goldenReturns`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap.golden_window_gap`
