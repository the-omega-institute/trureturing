# Ordinary integral circulant spectra

## Abstract

The ordinary real adjacency roots have an exact expansion by gcd class and by integer Ramanujan value.

**Definition 1.1 (Ordinary adjacency spectrum).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum`

*Formalization.* `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For every natural order n and finite divisor set D, ordinarySpectrum(n,D) is the multiset of real roots of the characteristic polynomial of adjacency(n,D), with algebraic multiplicity.

**Theorem 1.2 (Totient multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum_divisors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum_divisors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For positive order n and D a subset of all divisors of n, the ordinary spectrum is the sum over divisors g of n of φ(n/g) copies of the real part of the sum over d in D of the Ramanujan sum c(n/d,g). Coincident values add their multiplicities.

**Theorem 1.3 (Integer spectrum agrees with adjacency roots).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum_eq_intSpectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum_eq_intSpectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For positive n and every D contained in the divisors of n, the ordinary spectrum equals the multiset map of the integer Ramanujan spectrum under the integer-to-real cast.

**Definition 1.4 (Spectral injectivity at a fixed order).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.spectrumInjective`

*Formalization.* `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.spectrumInjective` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For each natural order n, the proposition says that for any finite sets D,E contained in the proper divisors of n, equality of their ordinary adjacency-root multisets implies D equals E.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum_divisors`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.ordinarySpectrum_eq_intSpectrum`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.spectrumInjective`
- Dependency: [D5/S3/Arith/RoldanCirculantEnergyP2Q3](../../../Arith/RoldanCirculantEnergyP2Q3.md)
