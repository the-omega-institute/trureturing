# Ordinary adjacency spectra at order 15t²

## Abstract

For prime t ≥ 7, the adjacency spectrum at order 15t² determines the proper-divisor set.

**Theorem 1.1 (Spectral injectivity at 15t²).**

$$\forall t : \mathbb{N}, (\operatorname{Prime}\left(t\right)) \Rightarrow ((7 \leq t) \Rightarrow (\forall D : \operatorname{Finset}\left(\mathbb{N}\right), \forall E : \operatorname{Finset}\left(\mathbb{N}\right), (D \subseteq \operatorname{ProperDivisors}\left(15 \cdot t^{2}\right)) \Rightarrow ((E \subseteq \operatorname{ProperDivisors}\left(15 \cdot t^{2}\right)) \Rightarrow ((\operatorname{roots}\left(\operatorname{charpoly}\left(\operatorname{adjacency}\left(15 \cdot t^{2}, D\right)\right)\right) = \operatorname{roots}\left(\operatorname{charpoly}\left(\operatorname{adjacency}\left(15 \cdot t^{2}, E\right)\right)\right)) \Rightarrow (D = E)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/SoFifteenSquare.spectrumInjective_15_mul_prime_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

Here adjacency(n,D) has entries 1 exactly where the gcd of the cyclic vertex difference with n lies in D. Its real characteristic-polynomial roots are a multiset, with every root counted at its algebraic multiplicity. Both divisor sets are arbitrary finite subsets of the proper positive divisors, including the empty set. For t > 16, the base slice spectra are recovered from the top layer. The other 3 primes are covered by kernel-checked moment certificates on all 2048 masks at each order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/SoFifteenSquare.spectrumInjective_15_mul_prime_sq`
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate](Certificate.md)
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift](PrimePowerLift.md)
