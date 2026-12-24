# Zhao's Catalan-Weighted Enumeration

## Abstract

The sortable permutations for 1-32 and 12-3 have a Catalan-weighted enumeration.

**Theorem 1.1 (The count for every positive size).**

$$\forall n \in Nat,\; 0 < n \Rightarrow tableFourSortingCount\left(n\right) = 1 + \sum_{k=1}^{n - 1} \left(n - k\right) \cdot catalan\left(k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/ZhaoAscentEnumeration.result` (`✓ std3`). ∎

*Resolves.* `Problems/zhao-table-four-vincular-stack-a294790` (proved) by `D5/S3/Combinatorics/VincularStack/ZhaoAscentEnumeration.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"zhao-table-four-vincular-stack-a294790","declaration_gid":"D5/S3/Combinatorics/VincularStack/ZhaoAscentEnumeration.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

The first stack is right-greedy and avoids 1-32 and 12-3. The count includes each permutation whose output avoids classical 231. With first entry one, only the identity is sortable.

For first entry b greater than one, choose a 213-avoiding order of the b minus one smaller entries and a cut in the ordered larger entries. The larger part goes immediately after b and the smaller part of that cut goes immediately after the largest entry below b. Both are increasing. There are n minus b plus one cuts, and value reflection identifies the choices of the smaller word with 231-avoiding permutations.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/ZhaoAscentEnumeration.result`
- Dependency: [D5/S3/Combinatorics/VincularStack/VincularStackCatalan](VincularStackCatalan.md)
- Dependency: [D5/S3/Combinatorics/VincularStack/ZhaoAscentBlocks](ZhaoAscentBlocks.md)
