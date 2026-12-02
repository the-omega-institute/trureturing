# BoundedRows

## Abstract

The bounded row length counts the short hooks in the ordinary row. Ordering runner thresholds gives the intervals that contribute each bounded row length.

The bounded row length counts the short hooks in the ordinary row. Ordering runner thresholds gives the intervals that contribute each bounded row length.

**Definition 1.1 (shortHookCount).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def shortHookCount (κ : YoungDiagram) (k i : ℕ) : ℕ

**Theorem 1.2 (shortHookCount_eq_abacus).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_eq_abacus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_eq_abacus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem shortHookCount_eq_abacus (κ : YoungDiagram) (k i : ℕ) : shortHookCount κ k i = ((Finset.range k).filter fun d : ℕ => Occupied κ (abacusHole κ i - (d : ℤ) - 1)).card

**Theorem 1.3 (abacusHole_downRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.abacusHole_downRow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.abacusHole_downRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacusHole_downRow (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (i : ℕ) : abacusHole κ (i + k + 1 - shortHookCount κ k i) = abacusHole κ i - (k + 1 : ℤ)

**Definition 1.4 (tailMin).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def tailMin (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (r : Fin (k + 1)) : ℤ

**Theorem 1.5 (tailMin_spec).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem tailMin_spec (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (r : Fin (k + 1)) : tailMin κ k core r % (k + 1 : ℤ) = r.val ∧ ∀ x : ℤ, x % (k + 1 : ℤ) = r.val → (Occupied κ x ↔ tailMin κ k core r ≤ x)

**Theorem 1.6 (tailMin_injective).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem tailMin_injective (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) : Function.Injective (tailMin κ k core)

**Definition 1.7 (runner).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.runner`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.runner` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def runner (k : ℕ) (x : ℤ) : Fin (k + 1)

**Theorem 1.8 (runner_val).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.runner_val`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.runner_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem runner_val (k : ℕ) (x : ℤ) : ((runner k x).val : ℤ) = x % (k + 1 : ℤ)

**Theorem 1.9 (occupied_iff_tailMin).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.occupied_iff_tailMin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.occupied_iff_tailMin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem occupied_iff_tailMin (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (x : ℤ) : Occupied κ x ↔ tailMin κ k core (runner k x) ≤ x

**Theorem 1.10 (shortHookCount_eq_tailRank).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_eq_tailRank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_eq_tailRank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem shortHookCount_eq_tailRank (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (i : ℕ) : shortHookCount κ k i = (Finset.univ.filter fun r : Fin (k + 1) => tailMin κ k core r < abacusHole κ i).card

**Definition 1.11 (sortedTail).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.sortedTail`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.sortedTail` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def sortedTail (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) : Fin (k + 1) ↪o ℤ

**Definition 1.12 (rankedRunner).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.rankedRunner`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.rankedRunner` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def rankedRunner (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) : Equiv.Perm (Fin (k + 1))

**Theorem 1.13 (rankedRunner_spec).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.rankedRunner_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.rankedRunner_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rankedRunner_spec (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (l : Fin (k + 1)) : tailMin κ k core (rankedRunner κ k core l) = sortedTail κ k core l

**Theorem 1.14 (boundedRow_rank_threshold).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRow_rank_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRow_rank_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedRow_rank_threshold (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (i : ℕ) (l : Fin (k + 1)) : l.val < shortHookCount κ k i ↔ sortedTail κ k core l < abacusHole κ i

**Theorem 1.15 (boundedRow_rank_interval).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRow_rank_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRow_rank_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedRow_rank_interval (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (i : ℕ) (l : Fin k) : shortHookCount κ k i = l.val + 1 ↔ sortedTail κ k core l.castSucc < abacusHole κ i ∧ abacusHole κ i < sortedTail κ k core l.succ

**Definition 1.16 (boundedRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def boundedRows (k : ℕ) (κ : YoungDiagram) : List ℕ

**Theorem 1.17 (count_rows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.count_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.count_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem count_rows (m : Multiplicities k) (i : Fin k) : (rows m).count (i.val + 1) = m i

**Theorem 1.18 (shortHookCount_pos_lt_height).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_pos_lt_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_pos_lt_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem shortHookCount_pos_lt_height {κ : YoungDiagram} {i k : ℕ} (h : 0 < shortHookCount κ k i) : i < κ.colLen 0

**Theorem 1.19 (boundedRows_length).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_length`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedRows_length (κ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) : (boundedRows k κ).length = κ.colLen 0

**Theorem 1.20 (boundedRows_get).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_get`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_get` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedRows_get (κ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (i : Fin (boundedRows k κ).length) : (boundedRows k κ).get i = shortHookCount κ k i.val

**Theorem 1.21 (core_eq_of_boundedRows_eq).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.core_eq_of_boundedRows_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.core_eq_of_boundedRows_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem core_eq_of_boundedRows_eq (κ τ : YoungDiagram) (hk : 0 < k) (hκ : IsCore k κ) (hτ : IsCore k τ) (hrows : boundedRows k κ = boundedRows k τ) : κ = τ

**Theorem 1.22 (boundedRows_count_at_height).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_count_at_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_count_at_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedRows_count_at_height (κ : YoungDiagram) (height p : ℕ) (hp : 0 < p) (hh : κ.colLen 0 ≤ height) : (boundedRows k κ).count p = ((Finset.range height).filter fun i => shortHookCount κ k i = p).card

**Theorem 1.23 (boundedRows_count).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedRows_count (κ : YoungDiagram) (core : IsCore k κ) (m : Multiplicities k) (hm : boundedRows k κ = rows m) (i : Fin k) : m i = ((Finset.range (κ.colLen 0)).filter fun j => sortedTail κ k core i.castSucc < abacusHole κ j ∧ abacusHole κ j < sortedTail κ k core i.succ).card

**Theorem 1.24 (card_range_residue).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.card_range_residue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.card_range_residue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem card_range_residue (gap period residue : ℕ) (hp : 0 < period) (hr : residue < period) : ((Finset.range gap).filter fun t => t % period = residue).card = gap / period + if residue < gap % period then 1 else 0

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.abacusHole_downRow`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRow_rank_interval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRow_rank_threshold`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_count`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_count_at_height`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_get`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.boundedRows_length`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.card_range_residue`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.core_eq_of_boundedRows_eq`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.count_rows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.occupied_iff_tailMin`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.rankedRunner`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.rankedRunner_spec`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.runner`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.runner_val`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_eq_abacus`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_eq_tailRank`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.shortHookCount_pos_lt_height`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.sortedTail`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin_injective`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows.tailMin_spec`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus](CoreAbacus.md)
