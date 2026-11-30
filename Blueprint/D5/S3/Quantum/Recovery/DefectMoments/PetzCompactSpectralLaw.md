# The integrated compact spectral law

## Abstract

The integrated compact spectral law.

**Theorem 1.1 (The measure of a positive contraction path).**

Lean statement: `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactSpectralLaw.exists_compact_spectral_law`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactSpectralLaw.exists_compact_spectral_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let U(v) be a complex matrix on an arbitrary finite index type and z(v) a Euclidean vector of that dimension. On v>0, require both paths continuous, 0≤U(v)≤I, and ‖z(v)‖² Lebesgue integrable. There exists a finite regular Borel measure μ on [0,1]. For every continuous real f on [0,1], the real quadratic form of f(U(v)) on z(v) is integrable over v>0 and its integral equals ∫f dμ. The total mass is the integral of ‖z(v)‖². For every t≥0 the same assertions hold for f(x)=(1+t x)⁻¹, whose matrix value is the actual inverse (I+t U(v))⁻¹. The spectral law comes from the positive linear functional of these integrated quadratic forms.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzCompactSpectralLaw.exists_compact_spectral_law`
