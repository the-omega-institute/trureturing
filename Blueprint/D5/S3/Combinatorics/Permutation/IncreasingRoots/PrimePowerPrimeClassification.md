# Increasing-Root Profiles at Prime-Power-Times-Prime Lengths

## Abstract

Every proper-divisor upset at a prime-power-times-prime length is an increasing-root profile.

**Theorem 1.1 (Two-block ceiling score and interval criterion).**

$$\forall x, y, tail, D, k: \mathbb{N}, 0 < D \implies x + y + tail = D \cdot k \implies (\operatorname{ceilDiv}\left(x, D\right) + \operatorname{ceilDiv}\left(y, D\right) \le k \iff \exists c: \mathbb{N}, y \le D \cdot c \land D \cdot c \le y + tail)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimePowerPrimeClassification.two_block_score_iff_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mathilde Bouvel, Guillaume Fertin, and Stéphane Vialette (2026). *Equitable Increasing Decompositions of Permutations*. DOI: [10.48550/arXiv.2612.05879](https://doi.org/10.48550/arXiv.2612.05879). URL: <https://arxiv.org/abs/2612.05879v1>.

*Commentary.*

For a positive part size D and total length Dk, the sum of the ceiling scores of blocks of widths x and y is at most k precisely when a multiple of D lies between y and y + tail, inclusive. The tail contributes to the total length.

**Theorem 1.2 (Realization of every upset).**

$$\forall p, q, a: \mathbb{N}, \operatorname{Prime}\left(p\right) \implies \operatorname{Prime}\left(q\right) \implies p \neq q \implies 1 \le a \implies \forall U: \operatorname{Set}\left(\mathbb{N}\right), \operatorname{ProperDivisorUpset}\left(p^{a} \cdot q, U\right) \implies \exists \pi: \operatorname{Perm}\left(\operatorname{Fin}\left(p^{a} \cdot q\right)\right), \operatorname{RootProfile}\left(\pi\right) = U$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimePowerPrimeClassification.all_upsets_prime_pow_mul_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mathilde Bouvel, Guillaume Fertin, and Stéphane Vialette (2026). *Equitable Increasing Decompositions of Permutations*. DOI: [10.48550/arXiv.2612.05879](https://doi.org/10.48550/arXiv.2612.05879). URL: <https://arxiv.org/abs/2612.05879v1>.

*Commentary.*

For distinct primes p and q and every exponent a at least one, every upward-closed set of proper nontrivial divisors of n = p^a q is the exact increasing-root profile of a permutation of length n. This gives the prime-power-times-prime family in Bouvel, Fertin and Vialette's question in §5.2.

Each proper nontrivial divisor lies in one of two divisibility chains, the powers p^h with 1 ≤ h ≤ a and the products p^h q with 0 ≤ h < a. The cross-chain relation from p^i to p^j q holds exactly when i ≤ j. Equal-width skew blocks realize the principal upsets, including the empty profile with n blocks of width one. Every other upset has a minimum exponent i on the pure chain and j on the mixed chain, with 0 ≤ j < i ≤ a.

Put M = p^i q, s = p^(a−i), and e = i−j. Choose B between 0 and M by the Chinese remainder theorem. It is zero modulo q and has residue 1 modulo p^i when j = 0, or residue p^e + 1 when j > 0. Thus B > 1, p does not divide B, and p^e divides B−1. When j > 0, p^(e+1) does not divide B−1. The two skew blocks have widths s(M−B) and s(B−1), followed by a higher ascending tail of length s.

At a count k with part size sD, the sum of the two ceiling scores is at most k exactly when a multiple of D lies between B−1 and B, inclusive. Below i on the pure chain, D = p^(i−h)q, so neither endpoint is a multiple of D. Below i on the mixed chain, D = p^(i−h), and B−1 is a multiple exactly when h ≥ j. At levels h ≥ i in either chain, the part size divides the first block width, so the two blocks and the tail fit within the count.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimePowerPrimeClassification.all_upsets_prime_pow_mul_prime`
- Truth anchor: `D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimePowerPrimeClassification.two_block_score_iff_interval`
- Dependency: [D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification](ExactClassification.md)
