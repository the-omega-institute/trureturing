# ResidueCycle

## Abstract

Full residue periods and a final open arc count the native bounded rows. Reduction keeps the open-arc remainders. The resulting permutation is exactly the cycle from the reduced multiplicities.

Full residue periods and a final open arc count the native bounded rows. Reduction keeps the open-arc remainders. The resulting permutation is exactly the cycle from the reduced multiplicities.

**Definition 1.1 (residueArcCount).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueArcCount`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueArcCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def residueArcCount (e : Equiv.Perm (Fin (k + 1))) (i : Fin k) : ℕ

**Theorem 1.2 (rowMultiplicity_eq_periods_add_arc).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.rowMultiplicity_eq_periods_add_arc`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.rowMultiplicity_eq_periods_add_arc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rowMultiplicity_eq_periods_add_arc (κ : YoungDiagram) (core : IsCore k κ) (m : Multiplicities k) (hm : boundedRows k κ = rows m) (i : Fin k) : let e := rankedRunner κ k core let T := sortedTail κ k core m i = (k - i.val) * ((T i.succ - T i.castSucc).toNat / (k + 1)) + residueArcCount e i ∧ m i % (k - i.val) = residueArcCount e i

**Definition 1.3 (residueWord).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def residueWord (e : Equiv.Perm (Fin (k + 1))) : List (Fin (k + 1))

**Theorem 1.4 (residueWord_nodup).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord_nodup`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord_nodup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem residueWord_nodup (e : Equiv.Perm (Fin (k + 1))) : (residueWord e).Nodup

**Theorem 1.5 (residueWord_count_of_rotation).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord_count_of_rotation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord_count_of_rotation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem residueWord_count_of_rotation (e : Equiv.Perm (Fin (k + 1))) (μ : Reduced k) (hμ : cycleWord k μ ~r residueWord e) (i : Fin k) : (μ i).val = residueArcCount e i

**Theorem 1.6 (reducedCycle_eq_residueWord).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.reducedCycle_eq_residueWord`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.reducedCycle_eq_residueWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem reducedCycle_eq_residueWord (κ : YoungDiagram) (core : IsCore k κ) (m : Multiplicities k) (hm : boundedRows k κ = rows m) : reducedCycle (reduce m) = (residueWord (rankedRunner κ k core)).formPerm

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.reducedCycle_eq_residueWord`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueArcCount`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord_count_of_rotation`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.residueWord_nodup`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ResidueCycle.rowMultiplicity_eq_periods_add_arc`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/BoundedRows](BoundedRows.md)
