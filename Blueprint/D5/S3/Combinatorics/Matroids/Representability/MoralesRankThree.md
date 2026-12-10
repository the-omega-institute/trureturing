# An affirmative rank-three answer to Morales Question 5.1

## Abstract

A nineteen-element orientable rank-three matroid is representable in characteristic 103 and excludes characteristic zero.

**Definition 1.1 (Integer columns).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.columns`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.columns` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The nineteen integer columns are the representatives of the projective construction in zero-based order.

**Definition 1.2 (Modified determinant signs).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an ordered triple of point indices, take the sign of its integer determinant, setting every permutation of (13,15,18) to zero.

**Theorem 1.3 (Finite support comparison).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.supportCertificate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.supportCertificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every increasing triple has matching zero tests for the determinant modulo 103 and the modified sign.

**Theorem 1.4 (Exact ordered-triple support).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.fieldDet_eq_zero_iff_chi`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.fieldDet_eq_zero_iff_chi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every ordered triple, its determinant over ZMod 103 vanishes exactly when its modified sign vanishes. Alternation and repeated-index identities extend the increasing-triple check to every triple.

**Theorem 1.5 (Three-term Grassmann–Plücker relations).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_GPValues`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_GPValues` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all five indices a,b,c,d,e, the terms chi(a,b,c)chi(a,d,e), −chi(a,b,d)chi(a,c,e), and chi(a,b,e)chi(a,c,d) are all zero or contain both 1 and −1. The determinant identity handles unaffected relations. For an affected relation, permute the four indices so that the first factor uses the exceptional triple. If either remaining index lies in the exceptional triple, all three products vanish. If both lie outside it, the three pivot sign checks force the other two terms to have opposite strict signs. The swaps preserve the sign condition, including repeated indices.

**Definition 1.6 (The matroid of the field columns).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The full finite index type Fin 19 carries the column matroid of the integer columns reduced over ZMod 103.

**Theorem 1.7 (Independence on every subset).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid_indep_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid_indep_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every subset I of Fin 19, independence in the matroid is equivalent to linear independence of the field columns on I.

**Theorem 1.8 (Rank three).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate axes form an independent triple, and any independent set in the three-dimensional ambient space has at most three elements.

**Theorem 1.9 (Ordered bases).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_ne_zero_iff_ordered_base`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_ne_zero_iff_ordered_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every triple, its sign is nonzero exactly when the ordered triple is injective and its range is a matroid basis. Since the matroid has rank three, every basis contains exactly three elements. Enumerating those elements as an injective triple gives a nonzero sign, so every basis occurs in the support.

**Definition 1.10 (Morales Definition 2.2 in rank three).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.IsRankThreeChirotope`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.IsRankThreeChirotope` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A function s from ordered triples to integers takes values in {−1,0,1}, is nonzero somewhere, and is negated by either adjacent swap. Its nonzero values are exactly the injective ordered triples whose ranges are bases of M. For every pivot and every four further indices, its three products s(a,b,c)s(a,d,e), −s(a,b,d)s(a,c,e), and s(a,b,e)s(a,c,d) are all zero or contain both −1 and 1.

**Theorem 1.11 (The modified sign is a chirotope).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_chirotope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_chirotope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sign range, nonzero value on (0,1,2), both adjacent swaps, ordered-basis support and all three-term sign relations hold on the same matroid.

**Theorem 1.12 (An orientable rank-three matroid requiring characteristic 103).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103` (`✓ std3`). ∎

*Resolves.* `Problems/morales-2026-rank-three-orientable-matroid` (proved) by `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"morales-2026-rank-three-orientable-matroid","declaration_gid":"D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Santiago Morales (2026). *Orientable matroids representable only in characteristic p*. DOI: [10.48550/arXiv.2612.14131](https://doi.org/10.48550/arXiv.2612.14131). URL: <https://arxiv.org/abs/2612.14131v1>.

*Commentary.*

There exists a matroid M on Fin 19 with ground equal to the whole type and extended rank 3. There exists a sign function on its ordered triples satisfying every clause of `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.IsRankThreeChirotope`.

The very same M has a representation by nineteen vectors of ZMod 103³ as in `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents`. Both constructions use `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.integerPoint` as their integer coordinates. Their reduction modulo 103 represents M, so both arguments use the same independence relation on every subset of Fin 19.

For every field K and every K-module V on an additive commutative group, every family w from Fin 19 to V representing M forces ringChar K = 103, by `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_same_independence`.

This answers the second sentence of Santiago Morales, Orientable matroids representable only in characteristic p, Question 5.1 (https://arxiv.org/html/2612.14131v1#S5.Thmtheorem1). The chirotope uses Definition 2.2 (https://arxiv.org/html/2612.14131v1#S2.Thmtheorem2). This nineteen-element construction gives an affirmative answer and an upper bound on rank-three ground size. The unrestricted minimum in the first sentence and rank-three optimality remain open.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.IsRankThreeChirotope`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.IsRankThreeChirotope`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_GPValues`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_chirotope`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.chi_ne_zero_iff_ordered_base`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.columns`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.exists_rank_three_orientable_only_char_103`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.fieldDet_eq_zero_iff_chi`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid_indep_iff`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.matroid_rank`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThree.supportCertificate`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.integerPoint`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_same_independence`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents`
- Dependency: [D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate](MoralesRankThreeCoordinate.md)
