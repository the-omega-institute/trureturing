# A bijection between marked plateaux

## Abstract

Whole-row value transpositions pair marked maximal and additive plateau occurrences.

In Problem 5.3, a (3, n)-permutation has two ordered permutation rows on the values 0 through n−1. Its fixed index row is implicit. At a column, levMax takes the maximum of the two row entries and levSum takes their sum. An occurrence of the consecutive pattern 11 specifies a left column i with i+1 < n and requires equality of the levels at i and i+1.

**Definition 1.1 (Value transposition in a row).**

Lean statement: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow`

*Formalization.* `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shaoshi Chen, Hanqian Fang, Sergey Kitaev, Candice X. T. Zhang (2025). *Patterns in Multi-dimensional Permutations*. DOI: [10.1016/j.ejc.2025.104203](https://doi.org/10.1016/j.ejc.2025.104203). URL: <https://arxiv.org/abs/2411.02897v1>.

*Commentary.*

Take any two distinct columns of a permutation row and put their entries in increasing order x < y. Postcompose the row with the transposition of the values y and x+n−y throughout the entire row.

**Lemma 1.2 (Effect at the two columns).**

Lean statement: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shaoshi Chen, Hanqian Fang, Sergey Kitaev, Candice X. T. Zhang (2025). *Patterns in Multi-dimensional Permutations*. DOI: [10.1016/j.ejc.2025.104203](https://doi.org/10.1016/j.ejc.2025.104203). URL: <https://arxiv.org/abs/2411.02897v1>.

*Commentary.*

The smaller value stays x and the larger value becomes x+n−y. Each strict orientation holds after reflection if and only if it held before. The new gap is n−y. The whole row is fixed exactly when 2y = x+n.

**Lemma 1.3 (The row map is an involution).**

Lean statement: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow_involution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shaoshi Chen, Hanqian Fang, Sergey Kitaev, Candice X. T. Zhang (2025). *Patterns in Multi-dimensional Permutations*. DOI: [10.1016/j.ejc.2025.104203](https://doi.org/10.1016/j.ejc.2025.104203). URL: <https://arxiv.org/abs/2411.02897v1>.

*Commentary.*

Reflect the row twice at the same distinct columns. The smaller entry stays fixed and the second reflection takes x+n−y back to y. The second transposition undoes the first throughout the whole row.

**Theorem 1.4 (The marked map transports the plateau condition).**

Lean statement: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.result` (`✓ std3`). ∎

*Resolves.* `Problems/chen-fang-kitaev-zhang-2025-marked-plateaux` (proved) by `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chen-fang-kitaev-zhang-2025-marked-plateaux","declaration_gid":"D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shaoshi Chen, Hanqian Fang, Sergey Kitaev, Candice X. T. Zhang (2025). *Patterns in Multi-dimensional Permutations*. DOI: [10.1016/j.ejc.2025.104203](https://doi.org/10.1016/j.ejc.2025.104203). URL: <https://arxiv.org/abs/2411.02897v1>.

*Commentary.*

For every n and every marked pair of permutation rows, the original columns have equal maxima exactly when their reflected columns have equal sums. Equal column maxima require opposite row orientations and equal row maxima. Equal column sums require opposite row orientations and equal row gaps. Reflection preserves both orientations and makes each gap n minus the original row maximum, so the two tests agree.

**Definition 1.5 (Equivalence of actual occurrences).**

Lean statement: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.markedPlateauEquiv`

*Formalization.* `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.markedPlateauEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shaoshi Chen, Hanqian Fang, Sergey Kitaev, Candice X. T. Zhang (2025). *Patterns in Multi-dimensional Permutations*. DOI: [10.1016/j.ejc.2025.104203](https://doi.org/10.1016/j.ejc.2025.104203). URL: <https://arxiv.org/abs/2411.02897v1>.

*Commentary.*

For each n, restrict the marked map to maximal-level plateaux in the forward direction and to additive-level plateaux in the inverse direction. Both directions transform the ordered rows and keep the marked column. Applying the map twice restores both rows. The occurrence types are empty for n below 2. At n = 2 both rows are fixed because the selected values are 0 and 1.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.markedPlateauEquiv`
- Truth anchor: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.result`
- Truth anchor: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow`
- Truth anchor: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow_involution`
- Truth anchor: `D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux.swapRow_spec`
