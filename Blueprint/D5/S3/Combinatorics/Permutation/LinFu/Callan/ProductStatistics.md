# The weighted count of a graft

## Abstract

Weighted statistics decompose across Callan tree products.

**Theorem 1.1 (The weighted count of a graft).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/ProductStatistics.attachRight_C_of_rankCuts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Callan/ProductStatistics.attachRight_C_of_rankCuts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Relabel the two factor trees along their sorted label lists and graft them to obtain T. If the retained factor has positive size and h is at most the first leaf label of T, the global C count at h equals the D count of the retained factor at the number of its nonroot labels below h, plus the C count of the detached factor at the number of its labels at most the last retained label.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/ProductStatistics.attachRight_C_of_rankCuts`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/ProductThreshold](ProductThreshold.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics](ScheduledStatistics.md)
