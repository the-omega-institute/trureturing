# Prime-power grid for divisor masks

## Abstract

Each proper-divisor subset at a three-prime order gives an eleven-bit mask whose expanded integer rows reproduce the adjacency-root multiset.

**Definition 1.1 (Ordinary adjacency spectrum).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum`

*Formalization.* `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For every natural order n and finite divisor set D, ordinarySpectrum(n,D) is the multiset of real roots of the characteristic polynomial of adjacency(n,D), with algebraic multiplicity.

**Theorem 1.2 (Totient multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum_divisors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum_divisors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For positive order n and D a subset of all divisors of n, the ordinary spectrum is the sum over divisors g of n of φ(n/g) copies of the real part of the sum over d in D of the Ramanujan sum c(n/d,g). Coincident values add their multiplicities.

**Theorem 1.3 (Integer spectrum agrees with adjacency roots).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum_eq_intSpectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum_eq_intSpectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For positive n and every D contained in the divisors of n, the ordinary spectrum equals the multiset map of the integer Ramanujan spectrum under the integer-to-real cast.

**Definition 1.4 (Spectral injectivity at a fixed order).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrumInjective`

*Formalization.* `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrumInjective` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For each natural order n, the proposition says that for any finite sets D,E contained in the proper divisors of n, equality of their ordinary adjacency-root multisets implies D equals E.

**Theorem 1.5 (Local maximal-row weights).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.localEntry_top_eq_totient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.localEntry_top_eq_totient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For prime p and natural a ≤ i, the local prime-grid entry at row i and column a equals the integer cast of the totient of p^a.

**Theorem 1.6 (From mask injectivity to adjacency spectral injectivity).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrum_injective_of_mask_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrum_injective_of_mask_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For pairwise distinct natural primes p,q,r, assume the expanded integer spectrum is injective on masks a,b below 2048. For D,E subsets of the proper positive divisors of p²qr, equality of the ordinary adjacency-root multisets at D and E implies D equals E. An actual divisor is recovered from its column, and the zero column is excluded by properness.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.localEntry_top_eq_totient`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum_divisors`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.ordinarySpectrum_eq_intSpectrum`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrumInjective`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrum_injective_of_mask_injective`
- Dependency: [D5/S3/Arith/RoldanCirculantEnergyP2Q3](../../../Arith/RoldanCirculantEnergyP2Q3.md)
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate](Certificate.md)
