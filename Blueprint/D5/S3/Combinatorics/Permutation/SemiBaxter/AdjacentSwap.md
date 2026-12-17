# Adjacent swaps for the middle-pair patterns

## Abstract

The two orders of the adjacent middle pair give equinumerous avoiders.

**Definition 1.1 (An adjacent increasing middle pair).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap.ContainsV2143`

*Formalization.* `D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap.ContainsV2143` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

The positions are i, j, j+1, k in increasing order with p[j] < p[i] < p[k] < p[j+1]. The one-based words permute 1 through n.

**Theorem 1.2 (The 2-41-3 and 2-14-3 avoidance counts).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap.middle_patterns_ncard`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap.middle_patterns_ncard` (`✓ std3`). ∎

*Citation.* Anisse Kasraoui (2013). *New Wilf-equivalence results for vincular patterns*. DOI: [10.1016/j.ejc.2012.07.006](https://doi.org/10.1016/j.ejc.2012.07.006). URL: <https://arxiv.org/pdf/1201.4317v1>.

*Commentary.*

Kasraoui’s Corollary 1.7(b) gives the same distribution of occurrence counts for the two patterns at each permutation size. The theorem here equates the counts with zero occurrences.

The Lean proof uses adjacent-swap normalization. Two neighbours may be exchanged if a value before the pair and a value after it lie strictly between the pair in increasing order. The ascending and descending orientations each terminate by a bounded pair-count measure.

Disjoint swaps commute and overlapping swaps on three entries rejoin by the outer-pair swap. Each equivalence class of eligible exchanges therefore has a unique terminal word in each orientation. The two terminal forms avoid 2-14-3 and 2-41-3 respectively, and normalization gives inverse maps between them.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap.ContainsV2143`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap.middle_patterns_ncard`
- Dependency: [D5/S0/Rewriting/NormalizationSystem](../../../../S0/Rewriting/NormalizationSystem.md)
- Dependency: [D5/S3/Combinatorics/WeakAscent/WeakAscentDefs](../../WeakAscent/WeakAscentDefs.md)
