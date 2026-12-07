# Ordinary adjacency spectra at order 75t

## Abstract

For prime t ≥ 7, the adjacency spectrum at order 75t determines the proper-divisor set.

**Theorem 1.1 (Spectral injectivity at 75t).**

$$\forall t : \mathbb{N}, (\operatorname{Prime}\left(t\right)) \Rightarrow ((7 \leq t) \Rightarrow (\forall D : \operatorname{Finset}\left(\mathbb{N}\right), \forall E : \operatorname{Finset}\left(\mathbb{N}\right), (D \subseteq \operatorname{ProperDivisors}\left(75 \cdot t\right)) \Rightarrow ((E \subseteq \operatorname{ProperDivisors}\left(75 \cdot t\right)) \Rightarrow ((\operatorname{roots}\left(\operatorname{charpoly}\left(\operatorname{adjacency}\left(75 \cdot t, D\right)\right)\right) = \operatorname{roots}\left(\operatorname{charpoly}\left(\operatorname{adjacency}\left(75 \cdot t, E\right)\right)\right)) \Rightarrow (D = E)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/SoSeventyFive.spectrumInjective_75_mul_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

Here adjacency(n,D) has entries 1 exactly where the gcd of the cyclic vertex difference with n lies in D. Its real characteristic-polynomial roots are a multiset, with every root counted at its algebraic multiplicity. Both divisor sets are arbitrary finite subsets of the proper positive divisors, including the empty set. For t > 76, the base slice spectra are recovered from the top layer. The other 18 primes are covered by kernel-checked moment certificates on all 2048 masks at each order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/SoSeventyFive.spectrumInjective_75_mul_prime`
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate](Certificate.md)
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift](PrimePowerLift.md)
