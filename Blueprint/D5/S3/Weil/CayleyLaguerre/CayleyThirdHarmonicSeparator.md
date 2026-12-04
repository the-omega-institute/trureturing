# A quantitative witness in the third complex moment

## Abstract

Which angular moment separates a finite zero sample from an anchored model?

Take a finite source on the unit circle and a model on three unit-circle nodes 1, u and v. Both have real weights summing to one. Assume that their first and second complex moments agree. The weights in either sample may have either sign. Once u and v are fixed, the projected discrepancy in the two third moments equals a weighted source average.

**Theorem 1.1 (A third-moment identity for matched unit-circle samples).**

$$separatorLaw(reading)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator.cayley_third_harmonic_separator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write Δm₃ for the source third moment minus the model third moment and V(z)=(z−1)(z−u)(z−v). The weighted source mean of |V|² equals −2 Re(conj(uv) Δm₃). Indeed, the Laurent expansion of |V|² on the unit circle has frequencies from −3 through 3. Mass and the first two moments cancel on subtraction. The model evaluates V to zero at all three support points. This identity holds for normalized signed real weights on both sides.

For a finite positively weighted sample of nontrivial zeros ρ of classical zeta, the second part of the Lean statement accepts an explicit RiemannHypothesis input. The repository theorem riemannHypothesis in D5.S3.Zeros.GRH supplies this input and yields Re ρ=1/2. Therefore the canonical Cayley coefficient z=(ρ−1)/ρ has unit modulus. This map omits 1 and sends different zeros to different phases. If the sample contains three distinct zeros, at least one corresponding z differs from u and v. Its weight times |z−1|²|z−u|²|z−v|² is strictly positive and bounds the measured gap from below.

The comparison applies to each anchored model satisfying the two matching equations. The registration reads the complex third moment. For example, the nodes 1 and (−3±4i)/5 with weights 3/8, 5/16 and 5/16 have the same first two moments as the three opposite nodes with the same weights. The projected discrepancy is 96/25. Erasing the third moment on both samples sets the measured discrepancy to zero.

## References

- Truth anchor: `D5/S3/Weil/CayleyLaguerre/CayleyThirdHarmonicSeparator.cayley_third_harmonic_separator`
- Dependency: [D5/S3/Midline/Cayley/CayleyUnitarityDefect](../../Midline/Cayley/CayleyUnitarityDefect.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/VonMangoldtCount/Foundation](../Mertens/Cryptids/VonMangoldtCount/Foundation.md)
