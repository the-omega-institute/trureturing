# A tie in the number of offending permutations

## Abstract

At length four, CSL and the top component (12)(34) each have four offending secrets.

**Definition 1.1 (Hiveley's strict comparison conjecture).**

$$claim=(\forall (n:\mathbb{N}), 4\leq n\implies \forall (p:\operatorname{LegalTop}\left(n\right)), p\neq \operatorname{CSL}\left(n\right)\implies \operatorname{offenderCount}\left(p\right)<\operatorname{offenderCount}\left(\operatorname{CSL}\left(n\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.claim` (`✓ std3`).

*Citation.* Aurora Hiveley (2026). *Repetition in Permutation Wordle*. DOI: [10.47443/dml.2026.112](https://doi.org/10.47443/dml.2026.112). URL: <https://www.dmlett.com/archive/v17/DML26_v17_pp93-100.pdf#page=8>.

*Commentary.*

LegalTop(n) consists of derangements of the n positions. A top component is fixed throughout a run and used when every position is wrong. At smaller sizes the component right-shifts the items among the wrong positions in increasing order, and each correct entry is locked. The component sends an item to its destination, so the next guess reads each wrong position from its inverse image. CSL(n) uses a left shift as its top component. Starting from the identity guess, a secret is offending if some position displays the same incorrect value at two distinct guess times. The offenderCount of a top component is the cardinality of its set of offending secret permutations. Section 4 conjectures that the CSL count strictly exceeds every competing count at the same length for all lengths at least four.

**Theorem 1.2 (An equal-count competitor at length four).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/hiveley-2026-strict-offending-permutations` (refuted) by `D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hiveley-2026-strict-offending-permutations","declaration_gid":"D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Aurora Hiveley (2026). *Repetition in Permutation Wordle*. DOI: [10.47443/dml.2026.112](https://doi.org/10.47443/dml.2026.112). URL: <https://www.dmlett.com/archive/v17/DML26_v17_pp93-100.pdf#page=8>.

*Commentary.*

The legal top component (12)(34) differs from CSL. Among the 24 secrets of length four, CSL repeats by guess three on 2413, 3142, 3421 and 4312. The strategy with top component (12)(34) repeats by guess three on 3412, 3421, 4312 and 4321. Every other secret for the respective strategy is solved by guess four and has no incorrect repetition through guess four. A solved guess stays equal to the secret at all later times because every position is locked. Both unrestricted counts are therefore four, which refutes the strict comparison.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.result`
