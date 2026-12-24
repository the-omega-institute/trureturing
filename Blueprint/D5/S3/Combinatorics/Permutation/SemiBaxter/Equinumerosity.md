# The 14-2-3 and 2-14-3 avoidance counts

## Abstract

The two literal vincular patterns have equal avoidance counts at every size.

**Theorem 1.1 (The ordered-block distribution of avoiders).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.level_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.level_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

Cut an avoider at its right-to-left maxima and count the active entries in each block. The front gap prepends 1. Inserting after active entry j before the end of block i gives first block i+j, residual block b_i-j and the later blocks. Inserting after the block end gives first block i+1 and the later blocks.

Each gap contributes one term, including gaps whose children have the same block sizes. This agrees with the suffix-cut transition on the entire level.

**Theorem 1.2 (Baxter–Shattuck Conjecture 22(2)).**

Lean statement: `D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.result` (`✓ std3`). ∎

*Resolves.* `Problems/beaton-britt-semi-baxter-wilf-equivalence` (proved) by `D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"beaton-britt-semi-baxter-wilf-equivalence","declaration_gid":"D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

Baxter–Shattuck Conjecture 22(2), §6, p. 19 of arXiv:1309.7111v2, states 14-2-3 ≡ 2-14-3. This is the cross-pair comparison in Beaton–Britt Conjecture 6.1(1), §6.2, p. 18 of arXiv:2612.16039v1.

For every n including zero, the number of permutations of 1 through n that avoid 14-2-3 equals the number that avoid 2-14-3.

The insertion proof counts 14-2-3 avoiders by the semi-Baxter rule. The same count follows for 210-avoiding weak ascent sequences from their root and descendant counts. The existing WeakAscent equinumerosity theorem transports this count to 2-41-3, and the adjacent-swap equivalence transports it to 2-14-3.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.level_eq`
- Truth anchor: `D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity.result`
- Dependency: [D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap](AdjacentSwap.md)
- Dependency: [D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution](BlockDistribution.md)
- Dependency: [D5/S3/Combinatorics/Permutation/SemiBaxter/Insertion](Insertion.md)
- Dependency: [D5/S3/Combinatorics/WeakAscent/WeakAscentSemiBaxter](../../WeakAscent/WeakAscentSemiBaxter.md)
