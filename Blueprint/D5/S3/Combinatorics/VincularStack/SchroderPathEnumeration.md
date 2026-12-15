# Schroeder Paths and Diagonal Steps

## Abstract

Schroeder paths admit a generating tree and a count by diagonal positions.

**Theorem 1.1 (The labelled tree).**

Lean statement: `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.paths_level`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.paths_level` (`✓ std3`). ∎

*Citation.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

Paths of size n correspond to level n of the labelled tree. Each path has label two plus the number of steps before its first down step. Prepend a diagonal step, or prepend an up step and insert a down step before the first old down step. Removing the first step and, for an up step, the first down step recovers the parent.

**Theorem 1.2 (Count by diagonal positions).**

Lean statement: `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.path_count_binomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.path_count_binomial` (`✓ std3`). ∎

*Citation.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

A path of size n with k up steps is determined by a Dyck word of semilength k and a choice of 2k positions among n plus k total steps. The other positions are diagonal. Summing the product of the binomial coefficient and Catalan number gives the cardinality.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.path_count_binomial`
- Truth anchor: `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.paths_level`
- Dependency: [D5/S3/Combinatorics/VincularStack/VincularStackSort](VincularStackSort.md)
