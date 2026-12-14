# Exact pairwise maximin share at surplus six

## Abstract

For every n ≥ 3, a positive integer additive profile on n+6 goods has distinct strict rankings, real row rank n, and optimal PMMS score 78/79.

Write n = k+3. The goods are nine old goods and k specials. The players are D, A, B and k indexed C players. A complete allocation is an owner map and permits empty bundles. For each ordered pair the maximin benchmark is the maximum smaller-side value over all bipartitions of the two bundles. The score is the minimum of the ratios capped at one. A zero benchmark contributes one.

All old weights are scaled by k+1. A and B retain the two corresponding rows of Gölz’s §3 example, whose exact 78/79 score Wu, Hou and Dong record. The C and D rows are (2,3,5,6,9,16,18,20,26) and (3,9,8,13,18,34,36,44,55). For special j, A and B have weight j+1. D and the C players have baseline 224(k+1)+j, with an extra k+1 for player C_j.

Every complete allocation has an obstructing cut of some pair’s pooled bundles with positive side values ℓ and r and 79u ≤ 78 min(ℓ,r), where u is the observer’s own value. A C or D player with no special supplies such a cut against a bundle with two specials or with a special and an old good. If all specials are singletons, A or B holding one supplies such a cut against a bundle with two old goods. Under the assumption that no obstructing cut exists, the nine old goods are allocated among (C,A,B) or (D,A,B). The checked certificate for that core supplies the cut, contradicting the assumption.

For attainment give D, A and B the old-good masks 266, 192 and 53 and each C player her indexed special. The six ordered comparisons between old players are checked on the D core. Against a special singleton, an old player can bound each cut minimum by the side without that special. A C player against an old bundle uses her special’s domination of all old goods. Between two C players the observer’s own special is heavier.

The first four old columns eliminate the D, A and B coefficients and the sum of the C coefficients in a real row relation. The special columns then eliminate every C coefficient. The special-weight blocks are disjoint from the old block within each row. Pairs of old rows reverse an old-good comparison, and two C rows reverse the order of their own specials. The attained maximum weight is 55 at k=0 and 226(k+1)−2 for k>0.

**Definition 1.1 (PMMS score of an allocation).**

Lean statement: `D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.allocationScore`

*Formalization.* `D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.allocationScore` (`✓ std3`).

*Citation.* Haoyu Wu, Zhe Hou, and Jin Song Dong (2026). *Sharp Nonexistence Threshold and Constant-Surplus Lifting for Pairwise Maximin Share*. DOI: [10.48550/arXiv.2612.14349](https://doi.org/10.48550/arXiv.2612.14349). URL: <https://arxiv.org/abs/2612.14349v1>.

*Commentary.*

Take the minimum clipped ordered-pair ratio. A zero benchmark or a diagonal entry contributes one.

**Theorem 1.2 (An exact surplus-six family).**

Lean statement: `D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family` (`✓ std3`). ∎

*Resolves.* `Problems/wu-hou-dong-2026-pmms-surplus-six-linear-weights` (proved) by `D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wu-hou-dong-2026-pmms-surplus-six-linear-weights","declaration_gid":"D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Haoyu Wu, Zhe Hou, and Jin Song Dong (2026). *Sharp Nonexistence Threshold and Constant-Surplus Lifting for Pairwise Maximin Share*. DOI: [10.48550/arXiv.2612.14349](https://doi.org/10.48550/arXiv.2612.14349). URL: <https://arxiv.org/abs/2612.14349v1>.

*Commentary.*

For every k = n−3 the explicit profile has positive integer weights strictly below 226(n−2), strict and pairwise distinct rankings, and full row rank over the reals. Every complete allocation has score at most 78/79, and the displayed allocation attains 78/79. This proves the last branch of the fourth question in §6, PDF pp. 7–8 of arXiv:2612.14349v1.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.allocationScore`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family`
