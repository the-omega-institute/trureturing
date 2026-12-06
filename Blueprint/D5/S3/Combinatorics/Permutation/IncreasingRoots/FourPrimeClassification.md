# Increasing-Root Profiles at Four Times an Odd Prime

## Abstract

Every proper-divisor upset at length four times an odd prime is an increasing-root profile.

**Theorem 1.1 (Realization of every upset).**

$$\forall q: \mathbb{N}, \operatorname{Prime}\left(q\right) \implies \operatorname{Odd}\left(q\right) \implies \forall U: \operatorname{Set}\left(\mathbb{N}\right), \operatorname{ProperDivisorUpset}\left(4 \cdot q, U\right) \implies \exists \pi: \operatorname{Perm}\left(\operatorname{Fin}\left(4 \cdot q\right)\right), \operatorname{RootProfile}\left(\pi\right) = U$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/IncreasingRoots/FourPrimeClassification.all_upsets_four_mul_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mathilde Bouvel, Guillaume Fertin, and Stéphane Vialette (2026). *Equitable Increasing Decompositions of Permutations*. DOI: [10.48550/arXiv.2612.05879](https://doi.org/10.48550/arXiv.2612.05879). URL: <https://arxiv.org/abs/2612.05879v1>.

*Commentary.*

For each odd prime q, every upward-closed set of proper nontrivial divisors of 4q is the exact increasing-root profile of a permutation of length 4q. This gives the 4q family in Bouvel, Fertin and Vialette's question in §5.2.

The proper nontrivial divisors are 2, 4, q and 2q. The only strict divisibility relations are from 2 to 4 and 2q and from q to 2q. Uniform skew blocks realize the principal upsets, with 4q skew blocks of width one giving the empty profile and one block of width 4q giving the full profile.

For a skew-block shape with a higher ascending tail, the scorer at count k sums the ceilings of the block widths divided by the part size 4q/k. The count occurs exactly when this sum is at most k.

Widths (2q+1, 1) with a tail of length 2q−2 give sums 3, 4, (q+3)/2 and q+2 at counts 2, 4, q and 2q, respectively. They realize the profile {4, q, 2q}.

A tail of length one with widths (3q−1, q) for q congruent to 1 modulo 4, or (3q, q−1) for q congruent to 3 modulo 4, gives sums 3, 4, q+1 and 2q at the same counts. These shapes realize {4, 2q}. Both constructions apply at q=3.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/IncreasingRoots/FourPrimeClassification.all_upsets_four_mul_prime`
- Dependency: [D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification](ExactClassification.md)
