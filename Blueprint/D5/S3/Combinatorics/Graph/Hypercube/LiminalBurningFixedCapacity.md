# Exact liminal burning at fixed capacity in sufficiently large cubes

## Abstract

For capacity k at least two and dimension n at least four times k plus five, the persistent burning time is n minus one.

**Theorem 1.1 (Exact fixed-capacity time).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.fixed_k_burning_time_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.fixed_k_burning_time_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

Assume k ≥ 2 and n ≥ 4k + 5. The Arsonist wins in n − 1 rounds by the uniform upper bound. The Saboteur prevents completion in n − 2 rounds using a prescribed-rank antichain on the coordinates other than a marker chosen from the opening.

The rank and incomparability conditions keep the intended later menus fresh. The lower strategy tracks surviving top-rank vertices through every eligible reply. Upward closure of winning horizons gives the exact time n − 1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.fixed_k_burning_time_eq`
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningUpper](LiminalBurningUpper.md)
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube/PrescribedRankAntichain](PrescribedRankAntichain.md)
