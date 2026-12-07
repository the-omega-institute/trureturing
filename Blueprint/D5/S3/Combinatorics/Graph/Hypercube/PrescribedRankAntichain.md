# Antichains with prescribed multiplicities by rank

## Abstract

A finite ground set of size at least four times the desired multiplicity plus four supports the same multiplicity at each rank from three to two below the top.

**Theorem 1.1 (Prescribed-rank antichains).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/PrescribedRankAntichain.exists_fixed_k_rank_antichain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Hypercube/PrescribedRankAntichain.exists_fixed_k_rank_antichain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

Let U be a finite ground set and k ≥ 1. If U has at least 4k + 4 elements, there is a family with exactly k subsets of U of rank r at every rank from 3 to |U| − 2, and empty fibers outside this interval. Any two distinct members across the family are incomparable under inclusion.

The construction builds a rainbow Sperner seed, uses disjoint reserves to produce k choices at each rank, then joins two rank bands with a marker and relative complements.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/PrescribedRankAntichain.exists_fixed_k_rank_antichain`
