# WeakCovers

## Abstract

The raw weak-cover relation is a strict core inclusion with cells of a single residue. Legal columns describe the exact multiplicity updates and raise degree by one.

The raw weak-cover relation is a strict core inclusion with cells of a single residue. Legal columns describe the exact multiplicity updates and raise degree by one.

**Theorem 1.1 (runner_of_val).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.runner_of_val`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.runner_of_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem runner_of_val (r : Fin (k + 1)) : runner k (r.val : ℤ) = r

**Theorem 1.2 (runner_pred_iff).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.runner_pred_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.runner_pred_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem runner_pred_iff (r : Fin (k + 1)) (x : ℤ) : runner k (x - 1) = runner k ((r.val : ℤ) - 1) ↔ runner k x = r

**Theorem 1.3 (exists_sameResidue_core_packet).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.exists_sameResidue_core_packet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.exists_sameResidue_core_packet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem exists_sameResidue_core_packet (κ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (r : Fin (k + 1)) (hdesc : tailMin κ k core r < tailMin κ k core (runner k ((r.val : ℤ) - 1))) : ∃ τ : YoungDiagram, IsCore k τ ∧ κ < τ ∧ ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = r.val

**Definition 1.4 (WeakCover).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.WeakCover`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.WeakCover` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def WeakCover (m n : Multiplicities k) : Prop

**Definition 1.5 (rawColumnTarget).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.rawColumnTarget`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.rawColumnTarget` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def rawColumnTarget (m : Multiplicities k) (i : Fin k) : Multiplicities k

**Definition 1.6 (weakCoverColumns).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.weakCoverColumns`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.weakCoverColumns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def weakCoverColumns (m : Multiplicities k) : Finset (Fin k)

**Theorem 1.7 (boundedRows_eq_rows_of_counts).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.boundedRows_eq_rows_of_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.boundedRows_eq_rows_of_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedRows_eq_rows_of_counts (κ : YoungDiagram) (core : IsCore k κ) (m : Multiplicities k) (counts : ∀ l : Fin k, (boundedRows k κ).count (l.val + 1) = m l) : boundedRows k κ = rows m

**Theorem 1.8 (sameResidue_rawColumnTarget).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.sameResidue_rawColumnTarget`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.sameResidue_rawColumnTarget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sameResidue_rawColumnTarget (κ τ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ) (same : ∀ c ∈ τ.cells \ κ.cells, content c % (k + 1 : ℤ) = residue) {m : Multiplicities k} (hm : boundedRows k κ = rows m) : ∃ i : Fin k, columnAddable m i ∧ boundedRows k τ = rows (rawColumnTarget m i) ∧ (((rankedRunner κ k core) i.castSucc).val : ℤ) = residue ∧ ∃ j : Fin (k + 1), i.castSucc < j ∧ (rankedRunner κ k core) j = runner k (((rankedRunner κ k core i.castSucc).val : ℤ) - 1) ∧ rankedRunner τ k core' = (rankedRunner κ k core).trans (Equiv.swap (rankedRunner κ k core i.castSucc) (rankedRunner κ k core j))

**Theorem 1.9 (degree_rawColumnTarget).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.degree_rawColumnTarget`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.degree_rawColumnTarget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem degree_rawColumnTarget (m : Multiplicities k) (i : Fin k) (ha : columnAddable m i) : degree (rawColumnTarget m i) = degree m + 1

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.WeakCover`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.boundedRows_eq_rows_of_counts`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.degree_rawColumnTarget`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.exists_sameResidue_core_packet`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.rawColumnTarget`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.runner_of_val`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.runner_pred_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.sameResidue_rawColumnTarget`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers.weakCoverColumns`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets](CoreCornerPackets.md)
