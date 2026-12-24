# Eight-slot closed survival interpolation

## Abstract

Symmetric amplitude data characterize feasible eight-slot probability spectra.

**Theorem 1.1 (The real inverse Fourier weights decide grid feasibility).**

Lean statement: `D5/S3/Analytic/Asymptotics/EightSlotSpectralInterpolation.eight_slot_spectral_interpolation`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/EightSlotSpectralInterpolation.eight_slot_spectral_interpolation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a be an even real amplitude table on the residues modulo eight, with a(0)=1. Take w to be the real part of its inverse discrete Fourier transform. The weights sum to one and reproduce a at the eight integer hold residues. Any real weight vector that reproduces the table is equal to w. A probability spectrum exists on the grid exactly when every w(k) is nonnegative.

Opposite Fourier terms have opposite imaginary parts, so the inverse is real. Fourier inversion then gives the interpolation and uniqueness. Isolating a(0) in the real inverse formula gives the weight bound w(k)≥(1−∑ⱼ≠₀|a(j)|)/8. In particular a nonzero-time absolute sum at most one suffices for a probability spectrum.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/EightSlotSpectralInterpolation.eight_slot_spectral_interpolation`
