# Deleting the minimum

## Abstract

Deleting the minimum

**Theorem 1.1 (avoids insertMin iff).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.avoids_insertMin_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.avoids_insertMin_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

With first occupied gap a, the word formed by incrementing the old ranks and inserting minima avoids 1212 exactly when the old word avoids 1212 and the crossing profile is at most a at each occupied gap. Any occurrence using minima has two of them in the smaller positions.

**Theorem 1.2 (primitive insertMin iff).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.primitive_insertMin_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.primitive_insertMin_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

The inserted word is a primitive avoider precisely when the reduced word avoids 1212, the occupied gaps are strictly increasing, each threshold is at most the first gap, and any equal adjacency of the reduced word lies across the first gap.

**Definition 1.3 (minimumEquiv).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.minimumEquiv`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.minimumEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

For each positive number of minima and each exact alphabet, deletion and reinsertion identify the specified minimum-position fiber with a mask and a reduced word. The mask and order of the remaining positions recover the original word.

**Theorem 1.4 (profile insertMin).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.profile_insertMin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.profile_insertMin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

At a cut in the inserted word take the maximum of two contributions. The old contribution is the relocated threshold at the cut obtained by counting old positions on the left. The new contribution is the last new minimum on the left if some new minimum lies on the right, and zero otherwise.

**Theorem 1.5 (Membership in the pulled-back cut).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.oldCut_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.oldCut_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

For a mask m on p old and s new positions, any natural cut c and any old index i in Fin p, i.val is strictly below oldCut m c exactly when (oldPos m i).val is strictly below c. The old positions form an increasing enumeration, so the selected old indices form an initial segment whose length is oldCut m c.

**Theorem 1.6 (Relocation of a one-based position).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.relocate_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.relocate_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

For a mask m on p old and s new positions and any i in Fin p, relocate m (i.val + 1) equals (oldPos m i).val + 1. The input lies between one and p, so relocate uses the old position embedding and returns the shifted position in one-based coordinates.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.avoids_insertMin_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.minimumEquiv`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.oldCut_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.primitive_insertMin_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.profile_insertMin`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum.relocate_pos`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1015](Song1015.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile](Song1212Profile.md)
