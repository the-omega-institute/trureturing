# Exact cutoff count for tiles among powers of two

## Abstract

An exact finite count of power-of-two tiles at every cutoff.

**Theorem 1.1 (The exact cutoff count).**

$$\forall (n:\mathbb{N}), \operatorname{countNonemptyTilingSubsets}\left(\operatorname{powers}\left(\operatorname{range}\left(n + 1\right)\right)\right) = \operatorname{integer}\left(n + 1\right) + \operatorname{choose}\left(n + 1, 2\right) + \sum_{k \in \operatorname{oddSizes}\left(n\right)} (\sum_{F \in \operatorname{acceptedSignatures}\left(k, n\right)} (\operatorname{multiplicity}\left(\operatorname{bktLabel}\left(\operatorname{powerDepth}\left(k\right)\right), \operatorname{range}\left(n + 1\right), k, F\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/ExactCutoffCount.exact_cutoff_count` (`✓ std3`). ∎

*Resolves.* `Problems/benjamini-kozma-tzalik-2026-power-of-two-tile-count` (proved) by `D5/S3/Combinatorics/IntegerTilings/ExactCutoffCount.exact_cutoff_count`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"benjamini-kozma-tzalik-2026-power-of-two-tile-count","declaration_gid":"D5/S3/Combinatorics/IntegerTilings/ExactCutoffCount.exact_cutoff_count","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Itai Benjamini, Gady Kozma, Elad Tzalik (2026). *The Number of Tiles of ℤᵈ*. DOI: [10.37236/14513](https://doi.org/10.37236/14513). URL: <https://arxiv.org/abs/2303.07956v2>.

*Commentary.*

The left side counts all nonempty subsets of the integer set of powers from 2⁰ through 2ⁿ that tile the integers by disjoint translates from some translation set. This is the counting clause of Benjamini, Kozma and Tzalik's Question 9. The odd sizes run from 3 through n + 1. Every singleton and pair tiles, and all larger even sizes are excluded.

For a size k and a positive exponent gap t, powerDepth gives the vector of exponents of the primes dividing k in 2ᵗ − 1. The candidate signatures are the nonempty subsets of the set of such vectors from gaps 1 through n. The accepted signatures are exactly those for which k times the independence number of the compressed prefix graph equals its order. Its vertices are products of words over the prime alphabets. Edges join distinct words whose common-prefix lengths form an allowed difference signature after ranking the occurring depths.

For a tile candidate of size k greater than one, use a positive cyclic modulus N whose prime divisors are exactly those of k. Sands's criterion requires the factor cardinalities to multiply to N and their nonzero cyclic differences to have disjoint gcd labels. For distinct integers a and b, the depth at a prime p dividing k of the cyclic difference gcd is min(vₚ(|a − b|), vₚ(N)). Enlarge the period by a sufficiently large power of k so every raw difference depth is strictly less than its coordinate height vₚ(N) at the enlarged modulus. The gcd depths of the candidate then equal its raw difference depths and the reduction is injective. In the prime-power word coordinates, Sands's criterion identifies complements with independent sets of the required size. Deleting an unused depth scales the independence number and graph order by the same prime, preserving the acceptance equality and giving the finite graph criterion for any prime support.

For a signature F, the multiplicity sums the size-k clique counts in the graphs allowing labels in U, over all U contained in F, with sign negative one to the power |F| − |U|. Thus each exponent subset with signature F contributes once. The cutoff formula uses only finite label sets and graphs. Clique and independence recurrences evaluate their counts by splitting on a selected vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/ExactCutoffCount.exact_cutoff_count`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/PowerEven](PowerEven.md)
