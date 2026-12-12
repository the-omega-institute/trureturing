# Variation of the squared Carleman multiplier

## Abstract

Variation of the squared Carleman multiplier

**Theorem 1.1 (The squared Carleman multiplier has total variation at most one half).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation.carlemanSpectrum_variation_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation.carlemanSpectrum_variation_le` (`✓ std3`). ∎

*Citation.* loning (2026). *Uniform finite-width comparison at order two for small spacing*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9957#issuecomment-7627558536>.

*Commentary.*

The multiplier is even. It increases to a maximum of one quarter on the negative half-line and decreases on the positive half-line. Each half-line contributes at most one quarter to the variation. Restriction to a set of frequencies cannot increase this bound.

**Theorem 1.2 (The whole-line variation equals the absolute derivative integral and is one half).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation.carlemanSpectrum_variation_eq_abs_deriv_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation.carlemanSpectrum_variation_eq_abs_deriv_integral` (`✓ std3`). ∎

*Citation.* loning (2026). *Uniform finite-width comparison at order two for small spacing*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9957#issuecomment-7627558536>.

*Commentary.*

The multiplier tends to zero at infinity. Intervals with endpoints at zero and at opposite frequencies recover the full variation in the limit. On each half-line the absolute derivative integrates to one quarter by the fundamental theorem of calculus and evenness.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation.carlemanSpectrum_variation_eq_abs_deriv_integral`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation.carlemanSpectrum_variation_le`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CarlemanFourier](CarlemanFourier.md)
