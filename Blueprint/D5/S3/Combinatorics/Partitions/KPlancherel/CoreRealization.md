# CoreRealization

## Abstract

Least positive residue gaps determine the ordered runner thresholds for a reduced shape. An abacus translation normalizes the charge and yields a native Young diagram with exactly those bounded rows.

Least positive residue gaps determine the ordered runner thresholds for a reduced shape. An abacus translation normalizes the charge and yields a native Young diagram with exactly those bounded rows.

**Theorem 1.1 (labelledMove_of_mem_projectedColumns).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization.labelledMove_of_mem_projectedColumns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization.labelledMove_of_mem_projectedColumns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem labelledMove_of_mem_projectedColumns (m μ : Reduced k) (i : Fin k) (h : i ∈ projectedColumns m μ) : LabelledMove (reducedCycle m) (reducedCycle μ) i.castSucc ((reducedCycle m).symm i.castSucc)

**Theorem 1.2 (exists_core_of_reduced).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization.exists_core_of_reduced`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization.exists_core_of_reduced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem exists_core_of_reduced (m : Reduced k) : ∃ κ : YoungDiagram, IsCore k κ ∧ boundedRows k κ = rows (liftReduced m)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization.exists_core_of_reduced`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization.labelledMove_of_mem_projectedColumns`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows](PieriRows.md)
