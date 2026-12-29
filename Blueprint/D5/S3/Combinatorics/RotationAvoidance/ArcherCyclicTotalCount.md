# Total count of circular 1432 avoiders

## Abstract

Rooting a cycle at its minimum counts the cycles that avoid 1432 in every rotation before imposing a one-line cutoff.

**Definition 1.1 (Bijection with circular words rooted at one).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount.singleCycleAvoidersEquivCircularAvoiders`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount.singleCycleAvoidersEquivCircularAvoiders` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Acknowledgement.* Ömer Eğecioğlu, Collier Gaiser, Mei Yin (2026). *Pattern avoidance in permutations and their rotations*. DOI: [10.48550/arXiv.2607.20750](https://doi.org/10.48550/arXiv.2607.20750). URL: <https://arxiv.org/abs/2607.20750v1>.

*Commentary.*

For positive n, read a single cycle on the zero-based labels from zero and add one to every label. This bijects the cycles avoiding 1432 in every cycle form with permutations of one through n that start at one and avoid 1432 in every rotation. The inverse recovers the cyclic successor of each label.

**Theorem 1.2 (Enumeration of circular 1432 avoiders).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount.card_singleCycle_avoids1432`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount.card_singleCycle_avoids1432` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Acknowledgement.* Ömer Eğecioğlu, Collier Gaiser, Mei Yin (2026). *Pattern avoidance in permutations and their rotations*. DOI: [10.48550/arXiv.2607.20750](https://doi.org/10.48550/arXiv.2607.20750). URL: <https://arxiv.org/abs/2607.20750v1>.

*Commentary.*

For every positive n there are 2^n + 1 - (2n + C(n, 3)) single cycles avoiding 1432 in every cycle form, with natural-number subtraction. Rotating the forbidden pattern gives 4321, and complementing gives the circular 1234 count. Removing the minimum from a 1234-avoiding circle rooted there and relabeling the tail reduces the count to permutations of size n - 1 avoiding 123 and 3412.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount.card_singleCycle_avoids1432`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount.singleCycleAvoidersEquivCircularAvoiders`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge](ArcherRootedCycleBridge.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/RotationAvoidanceEnumeration](RotationAvoidanceEnumeration.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/RotationAvoidanceSymmetry](RotationAvoidanceSymmetry.md)
