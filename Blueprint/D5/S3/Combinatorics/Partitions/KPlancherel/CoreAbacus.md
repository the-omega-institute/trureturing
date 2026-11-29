# CoreAbacus

## Abstract

A core has no hook of length exactly k+1. The abacus expresses this condition by closure of occupied positions upwards by the period k+1.

A core has no hook of length exactly k+1. The abacus expresses this condition by closure of occupied positions upwards by the period k+1.

**Definition 1.1 (hookLength).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.hookLength`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.hookLength` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def hookLength (κ : YoungDiagram) (c : ℕ × ℕ) : ℕ

**Definition 1.2 (IsCore).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.IsCore`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.IsCore` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def IsCore (k : ℕ) (κ : YoungDiagram) : Prop

**Definition 1.3 (abacusBead).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def abacusBead (κ : YoungDiagram) (j : ℕ) : ℤ

**Definition 1.4 (abacusHole).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def abacusHole (κ : YoungDiagram) (i : ℕ) : ℤ

**Definition 1.5 (Occupied).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.Occupied`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.Occupied` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def Occupied (κ : YoungDiagram) (x : ℤ) : Prop

**Theorem 1.6 (abacusBead_strictMono).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead_strictMono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead_strictMono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacusBead_strictMono (κ : YoungDiagram) : StrictMono (abacusBead κ)

**Theorem 1.7 (abacusHole_strictAnti).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole_strictAnti`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole_strictAnti` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacusHole_strictAnti (κ : YoungDiagram) : StrictAnti (abacusHole κ)

**Theorem 1.8 (abacusBead_lt_hole_iff).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead_lt_hole_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead_lt_hole_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacusBead_lt_hole_iff (κ : YoungDiagram) (i j : ℕ) : abacusBead κ j < abacusHole κ i ↔ (i, j) ∈ κ

**Theorem 1.9 (abacus_hook_gap).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_hook_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_hook_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacus_hook_gap (κ : YoungDiagram) {i j : ℕ} (hc : (i, j) ∈ κ) : (hookLength κ (i, j) : ℤ) = abacusHole κ i - abacusBead κ j

**Theorem 1.10 (abacusHole_of_ge_height).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole_of_ge_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole_of_ge_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacusHole_of_ge_height (κ : YoungDiagram) {i : ℕ} (hi : κ.colLen 0 ≤ i) : abacusHole κ i = -(i : ℤ) - 1

**Theorem 1.11 (abacus_not_occupied_iff).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_not_occupied_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_not_occupied_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacus_not_occupied_iff (κ : YoungDiagram) (x : ℤ) : ¬ Occupied κ x ↔ ∃ i : ℕ, abacusHole κ i = x

**Theorem 1.12 (exists_abacus_translate).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.exists_abacus_translate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.exists_abacus_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem exists_abacus_translate (occupied : ℤ → Prop) (low : ∀ x < 0, ¬ occupied x) (cutoff : ℕ) (high : ∀ x : ℤ, (cutoff : ℤ) ≤ x → occupied x) : ∃ κ : YoungDiagram, ∃ shift : ℕ, ∀ x : ℤ, Occupied κ x ↔ occupied (x + shift)

**Theorem 1.13 (isCore_iff_abacus_closed).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.isCore_iff_abacus_closed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.isCore_iff_abacus_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem isCore_iff_abacus_closed (κ : YoungDiagram) (k : ℕ) : IsCore k κ ↔ ∀ x : ℤ, Occupied κ x → Occupied κ (x + (k + 1 : ℤ))

**Theorem 1.14 (abacus_residue_tail).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_residue_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_residue_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem abacus_residue_tail (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (r : Fin (k + 1)) : ∃! b : ℤ, b % (k + 1 : ℤ) = r.val ∧ ∀ x : ℤ, x % (k + 1 : ℤ) = r.val → (Occupied κ x ↔ b ≤ x)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.IsCore`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.Occupied`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead_lt_hole_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusBead_strictMono`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole_of_ge_height`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacusHole_strictAnti`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_hook_gap`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_not_occupied_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.abacus_residue_tail`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.exists_abacus_translate`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.hookLength`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus.isCore_iff_abacus_closed`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient](SourceCoefficient.md)
