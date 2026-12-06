# Increasing-Root Profiles at Products of Two Prime Squares

## Abstract

Every proper-divisor upset at a product of two distinct prime squares is an increasing-root profile.

**Theorem 1.1 (Realization of every upset).**

$$\forall p, q: \mathbb{N}, \operatorname{Prime}\left(p\right) \implies \operatorname{Prime}\left(q\right) \implies p \neq q \implies \forall U: \operatorname{Set}\left(\mathbb{N}\right), \operatorname{ProperDivisorUpset}\left(p^{2} \cdot q^{2}, U\right) \implies \exists \pi: \operatorname{Perm}\left(\operatorname{Fin}\left(p^{2} \cdot q^{2}\right)\right), \operatorname{RootProfile}\left(\pi\right) = U$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimeSquareProductClassification.all_upsets_prime_square_mul_prime_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mathilde Bouvel, Guillaume Fertin, and Stéphane Vialette (2026). *Equitable Increasing Decompositions of Permutations*. DOI: [10.48550/arXiv.2612.05879](https://doi.org/10.48550/arXiv.2612.05879). URL: <https://arxiv.org/abs/2612.05879v1>.

*Commentary.*

For distinct primes p and q, every upward-closed set of proper nontrivial divisors of n = p²q² is the exact increasing-root profile of a permutation of length n. This settles the p²q² family within Bouvel, Fertin and Vialette's question in §5.2.

A root count k corresponds to the part size d = n/k. This complement reverses divisibility and converts a count upset to a size downset. The seven proper sizes are p, p², q, pq, p²q, q² and pq². Their prime exponent pairs identify divisibility with coordinatewise order. There are eighteen antichains of maximal elements of downsets: the empty set, seven singletons, nine pairs and the triple {p², pq, q²}.

Equal-width skew blocks give the principal size downsets, including the empty profile. The identity permutation gives the full profile, whose size antichain is {p²q, pq²}.

For an interval [lo, hi] with 0 < lo ≤ hi < n, take the skew sum of two ascending blocks of widths lo and n−hi, followed by a higher ascending tail of length hi−lo. At count k with d = n/k, the sum of the two ceiling scores is at most k exactly when a multiple of d lies in the closed interval, by the two-block score criterion for x = n−hi, y = lo and tail = hi−lo.

For the four pairs {p^a, q^b}, with a and b each either one or two, the Chinese remainder theorem gives 0 < B < n with B congruent to p^a modulo p² and to q^b+1 modulo q². The interval [B−1,B] admits precisely the proper sizes dividing p^a or q^b. For the pair {p²q,q²}, choose 0 < B < p²q with B congruent to zero modulo p² and to one modulo q. In [q(B−1),qB], a size divisible by q can hit only the endpoints, and any proper size coprime to q divides p². Thus this interval admits exactly the required downset. Interchanging the two primes gives {p²,pq²}.

For {pq,q²}, take the skew sum of p blocks of length L = pq², each with the first two positions exchanged within an otherwise increasing block. Every increasing part lies in a single block, and the two inverted positions belong to different parts. Consequently a size d can occur only if d divides L and d < L. Conversely, writing L = sd with s ≥ 2, the local positions in each residue class modulo s form an increasing part of size d. The resulting proper sizes are precisely those dividing pq or q². Exchanging the primes realizes {p²,pq}.

For the triple, order the primes so p < q and put A = p²q and ℓ = A floor(q²/A). The three integers q², ℓ+p² and ℓ+pq lie strictly between ℓ and ℓ+A. Their enclosing closed interval contains a multiple of each required size and avoids every multiple of A. Since q²−ℓ is a positive multiple of q and p+1 ≤ q, one has ℓ+A ≤ pq². The interval also avoids multiples of pq². Every remaining proper size divides at least one of p², pq and q².

These constructions realize every generator pattern. Reversing the divisibility complement returns precisely the prescribed count upset, with counts outside the proper nontrivial divisors excluded.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimeSquareProductClassification.all_upsets_prime_square_mul_prime_square`
- Dependency: [D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification](ExactClassification.md)
- Dependency: [D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimePowerPrimeClassification](PrimePowerPrimeClassification.md)
