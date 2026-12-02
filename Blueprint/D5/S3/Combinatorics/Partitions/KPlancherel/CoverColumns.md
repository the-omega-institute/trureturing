# CoverColumns

## Abstract

A finite sum over the legal raw columns realizes the one-step ratio in the paper. The abacus characterizes each positive-width column by the first occupied position after the boundary vacancy.

A finite sum over the legal raw columns realizes the one-step ratio in the paper. The abacus characterizes each positive-width column by the first occupied position after the boundary vacancy.

**Definition 1.1 (projectedColumns).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.projectedColumns`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.projectedColumns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def projectedColumns (m μ : Reduced k) : Finset (Fin k)

**Theorem 1.2 (residueWord_formPerm_apply).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_formPerm_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_formPerm_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem residueWord_formPerm_apply (e : Equiv.Perm (Fin (k + 1))) (l : Fin (k + 1)) : (residueWord e).formPerm l = e.symm (runner k ((e l).val + 1))

**Theorem 1.3 (residueWord_exchange).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem residueWord_exchange (e : Equiv.Perm (Fin (k + 1))) (a b : Fin (k + 1)) : (residueWord (e.trans (Equiv.swap (e a) (e b)))).formPerm = exchange (residueWord e).formPerm a b

**Theorem 1.4 (residueWord_predecessor).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_predecessor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_predecessor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem residueWord_predecessor (e : Equiv.Perm (Fin (k + 1))) {a b : Fin (k + 1)} (h : e b = runner k (((e a).val : ℤ) - 1)) : (residueWord e).formPerm b = a

**Theorem 1.5 (rows_injective).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.rows_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.rows_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_injective : Function.Injective (@rows k)

**Theorem 1.6 (rawColumnTarget_injective).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.rawColumnTarget_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.rawColumnTarget_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rawColumnTarget_injective (m : Multiplicities k) : Function.Injective (rawColumnTarget m)

**Theorem 1.7 (weakCoverColumns_iff_first_occupied_row).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.weakCoverColumns_iff_first_occupied_row`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.weakCoverColumns_iff_first_occupied_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weakCoverColumns_iff_first_occupied_row (hk : 0 < k) {m : Multiplicities k} (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) (i : Fin k) : i ∈ weakCoverColumns m ↔ ∃ j : ℕ, shortHookCount κ k j = i.val ∧ Occupied κ (abacusHole κ j + 1) ∧ ¬ Occupied κ (abacusHole κ (j + k + 1 - shortHookCount κ k j) + 1)

**Theorem 1.8 (occupied_after_hole_of_ge_height).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.occupied_after_hole_of_ge_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.occupied_after_hole_of_ge_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem occupied_after_hole_of_ge_height (κ : YoungDiagram) {j : ℕ} (hj : κ.colLen 0 ≤ j) : Occupied κ (abacusHole κ j + 1) ↔ j = κ.colLen 0

**Theorem 1.9 (abacusHole_prev_of_not_occupied).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.abacusHole_prev_of_not_occupied`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.abacusHole_prev_of_not_occupied` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacusHole_prev_of_not_occupied (κ : YoungDiagram) {j : ℕ} (h : ¬ Occupied κ (abacusHole κ j + 1)) : 0 < j ∧ abacusHole κ (j - 1) = abacusHole κ j + 1

**Theorem 1.10 (shortHookCount_prev_eq_iff).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.shortHookCount_prev_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.shortHookCount_prev_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem shortHookCount_prev_eq_iff (κ : YoungDiagram) (core : IsCore k κ) {j : ℕ} (hj : 0 < j) (hnext : ¬ Occupied κ (abacusHole κ (j + k + 1 - shortHookCount κ k j) + 1)) : shortHookCount κ k (j - 1) = shortHookCount κ k j ↔ ¬ Occupied κ (abacusHole κ j + 1)

**Theorem 1.11 (bottom_mem_weakCoverColumns).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.bottom_mem_weakCoverColumns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.bottom_mem_weakCoverColumns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem bottom_mem_weakCoverColumns (hk : 0 < k) {m : Multiplicities k} (κ : YoungDiagram) (core : IsCore k κ) (hm : boundedRows k κ = rows m) : (⟨0, hk⟩ : Fin k) ∈ weakCoverColumns m

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.abacusHole_prev_of_not_occupied`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.bottom_mem_weakCoverColumns`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.occupied_after_hole_of_ge_height`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.projectedColumns`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.rawColumnTarget_injective`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_exchange`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_formPerm_apply`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.residueWord_predecessor`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.rows_injective`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.shortHookCount_prev_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns.weakCoverColumns_iff_first_occupied_row`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct](RectangleProduct.md)
