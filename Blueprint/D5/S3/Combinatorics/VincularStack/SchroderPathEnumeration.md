# Schroeder Paths and Diagonal Steps

## Abstract

Schroeder paths admit a generating tree and a count by diagonal positions.

**Theorem 1.1 (The labelled tree).**

Lean statement: `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.paths_level`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.paths_level` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jason Bandlow, Eric S. Egge, Kendra Killpatrick (2002). *A Weight-Preserving Bijection Between Schröder Paths and Schröder Permutations*. DOI: [10.1007/s000260200000](https://doi.org/10.1007/s000260200000). URL: <https://ericegge.net/papers/schroderperm.pdf>.

*Commentary.*

There is a label-preserving bijection from paths of size n to level n of the tree. The label is two plus the length of the initial run of steps other than down. One child prepends a diagonal. Each other child prepends an up step and inserts a down step after a chosen prefix of that run, including the empty prefix and the full run. If there is no old down step, the full run is the whole path. The empty path has a diagonal child and an up-down child. Removing the first step and, for an up step, the first down recovers the parent.

**Theorem 1.2 (Count by diagonal positions).**

Lean statement: `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.path_count_binomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.path_count_binomial` (`✓ std3`). ∎

*Citation.* Jason Bandlow, Eric S. Egge, Kendra Killpatrick (2002). *A Weight-Preserving Bijection Between Schröder Paths and Schröder Permutations*. DOI: [10.1007/s000260200000](https://doi.org/10.1007/s000260200000). URL: <https://ericegge.net/papers/schroderperm.pdf>.

*Commentary.*

A path of size n with k up steps is determined by a Dyck word of semilength k and a choice of 2k positions among n plus k total steps. The other positions are diagonal. Summing the product of the binomial coefficient and Catalan number gives the cardinality. Bandlow, Egge and Killpatrick use this count in Section 2.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.path_count_binomial`
- Truth anchor: `D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration.paths_level`
- Dependency: [D5/S3/Combinatorics/VincularStack/VincularStackSort](VincularStackSort.md)
