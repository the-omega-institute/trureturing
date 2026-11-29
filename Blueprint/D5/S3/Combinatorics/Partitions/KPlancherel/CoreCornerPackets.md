# CoreCornerPackets

## Abstract

Adding all corners of one residue changes the adjacent runner thresholds. Their ranks determine the resulting raw row update.

Adding all corners of one residue changes the adjacent runner thresholds. Their ranks determine the resulting raw row update.

**Definition 1.1 (content).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.content`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.content` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1

**Theorem 1.2 (consecutive_residue_ne).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.consecutive_residue_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.consecutive_residue_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem consecutive_residue_ne (k : ℕ) (hk : 0 < k) (x : ℤ) : (x + 1) % (k + 1 : ℤ) ≠ x % (k + 1 : ℤ)

**Theorem 1.3 (sameResidue_corner_boundary).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_corner_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_corner_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sameResidue_corner_boundary (κ τ : YoungDiagram) (k : ℕ) (hk : 0 < k) (r : ℤ) (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = r) {i j : ℕ} (hc : (i, j) ∈ τ.cells \ κ.cells) : abacusHole κ i = content (i, j) - 1 ∧ abacusBead κ j = content (i, j) ∧ abacusHole τ i = content (i, j) ∧ abacusBead τ j = content (i, j) - 1

**Theorem 1.4 (runner_eq_iff).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.runner_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.runner_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem runner_eq_iff {k : ℕ} {x y : ℤ} : runner k x = runner k y ↔ x % (k + 1 : ℤ) = y % (k + 1 : ℤ)

**Theorem 1.5 (tailMin_runner).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.tailMin_runner`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.tailMin_runner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem tailMin_runner (κ : YoungDiagram) (core : IsCore k κ) (r : Fin (k + 1)) : runner k (tailMin κ k core r) = r

**Theorem 1.6 (sameResidue_occupancy_changes).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_occupancy_changes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_occupancy_changes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sameResidue_occupancy_changes (κ τ : YoungDiagram) (hk : 0 < k) (hle : κ ≤ τ) (residue : ℤ) (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue) : (∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔ Occupied κ x ∧ ¬ Occupied τ x) ∧ (∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x + 1) ↔ ¬ Occupied κ x ∧ Occupied τ x)

**Theorem 1.7 (sameResidue_core_packet).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_core_packet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_core_packet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sameResidue_core_packet (κ τ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ) (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue) : ∃ r s : Fin (k + 1), s = runner k ((r.val : ℤ) - 1) ∧ (r.val : ℤ) = residue ∧ tailMin κ k core r < tailMin κ k core s ∧ (∀ t, tailMin τ k core' t = if t = r then tailMin κ k core s + 1 else if t = s then tailMin κ k core r - 1 else tailMin κ k core t) ∧ ∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔ runner k x = r ∧ tailMin κ k core r ≤ x ∧ x - 1 < tailMin κ k core s

**Theorem 1.8 (rankedRunner_of_packet).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.rankedRunner_of_packet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.rankedRunner_of_packet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rankedRunner_of_packet (κ τ : YoungDiagram) (core : IsCore k κ) (core' : IsCore k τ) {r s : Fin (k + 1)} (hlt : tailMin κ k core r < tailMin κ k core s) (minima : ∀ t, tailMin τ k core' t = if t = r then tailMin κ k core s + 1 else if t = s then tailMin κ k core r - 1 else tailMin κ k core t) : rankedRunner τ k core' = (rankedRunner κ k core).trans (Equiv.swap r s)

**Theorem 1.9 (sameResidue_boundedRow_update).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_boundedRow_update`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_boundedRow_update` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sameResidue_boundedRow_update (κ τ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ) (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue) {r s : Fin (k + 1)} (hrs : tailMin κ k core r < tailMin κ k core s) (minima : ∀ t, tailMin τ k core' t = if t = r then tailMin κ k core s + 1 else if t = s then tailMin κ k core r - 1 else tailMin κ k core t) (packet : ∀ x : ℤ, (∃ c ∈ τ.cells \ κ.cells, content c = x) ↔ runner k x = r ∧ tailMin κ k core r ≤ x ∧ x - 1 < tailMin κ k core s) : let a := (rankedRunner κ k core).symm r ∃ row : ℕ, shortHookCount κ k row = a.val ∧ ∀ j : ℕ, shortHookCount τ k j = shortHookCount κ k j + if j = row then 1 else 0

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.consecutive_residue_ne`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.content`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.rankedRunner_of_packet`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.runner_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_boundedRow_update`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_core_packet`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_corner_boundary`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.sameResidue_occupancy_changes`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets.tailMin_runner`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle](ResidueCycle.md)
