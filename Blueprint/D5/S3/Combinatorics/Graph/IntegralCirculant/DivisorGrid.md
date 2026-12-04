# Prime-power grid for divisor masks

## Abstract

Each proper-divisor subset at a three-prime order gives an eleven-bit mask whose expanded integer rows reproduce the adjacency-root multiset.

**Theorem 1.1 (Local maximal-row weights).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.localEntry_top_eq_totient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.localEntry_top_eq_totient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For prime p and natural a ≤ i, the local prime-grid entry at row i and column a equals the integer cast of the totient of p^a.

**Theorem 1.2 (From mask injectivity to adjacency spectral injectivity).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrum_injective_of_mask_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrum_injective_of_mask_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For pairwise distinct natural primes p,q,r, assume the expanded integer spectrum is injective on masks a,b below 2048. For D,E subsets of the proper positive divisors of p²qr, equality of the ordinary adjacency-root multisets at D and E implies D equals E. An actual divisor is recovered from its column, and the zero column is excluded by properness.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.localEntry_top_eq_totient`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.spectrum_injective_of_mask_injective`
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/MaskModel](MaskModel.md)
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum](Spectrum.md)
