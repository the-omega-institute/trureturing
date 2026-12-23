# Crossing profiles

## Abstract

Crossing profiles

**Definition 1.1 (profile).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.profile`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.profile` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

At gap b, take the maximum of zero and the positive positions i at or before b with an equal letter strictly after b.

**Theorem 1.2 (profile duplicate).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.profile_duplicate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.profile_duplicate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

For any word, let t be the positive position of the letter to duplicate. Cuts before t keep their old value. The new internal cut has value t. At a cut b after both copies, take the old value at b − 1 and add one exactly when that value is at least t.

**Theorem 1.3 (duplicate eligible).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.duplicate_eligible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.duplicate_eligible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

At an old cut b at or after t, the doubled profile at b + 1 is at most t exactly when the old profile at b is strictly less than t. This includes the gap immediately after the right copy and the terminal gap.

**Theorem 1.4 (avoids comp iff).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.avoids_comp_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.avoids_comp_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Precomposing with any monotone surjection of chains preserves avoidance of the alternating pattern. Consecutive indices in a scattered occurrence have unequal letters, so their images remain strictly increasing.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.avoids_comp_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.duplicate_eligible`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.profile`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile.profile_duplicate`
