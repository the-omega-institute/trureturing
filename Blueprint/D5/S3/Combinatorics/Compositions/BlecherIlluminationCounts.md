# Counting lit cells by marked objects

## Abstract

An additive identity relating square-cell counts to node counts at consecutive weights.

**Theorem 1.1 (Additive identity for the total lit-cell count).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts.totalCells_add_totalNodes_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts.totalCells_add_totalNodes_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For every natural n, the lit-cell count at n + 2 plus the lit-node count at n + 1 equals the lit-node counts at n + 2 and n plus 2 to the power n. Partition marked nodes at weight n + 1 into top and interior marks. Top marks are strict records. Lowering an interior marked part by one gives a marked node of weight n. For the cell correction, lowering a marked nonfirst jump of size at least two gives a nonfirst record at weight one smaller. Each positive-weight composition contributes one first record.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts.totalCells_add_totalNodes_succ`
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherIllumination](BlecherIllumination.md)
