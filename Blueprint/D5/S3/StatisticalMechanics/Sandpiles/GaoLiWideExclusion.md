# Gao–Li Conjecture 6.2

## Abstract

All ordered strong path grids satisfy the complete maximal identity classification.

**Theorem 1.1 (singular column weight dvd mass).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.singular_column_weight_dvd_mass`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.singular_column_weight_dvd_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

All ordered strong path grids satisfy the complete maximal identity classification.

**Theorem 1.2 (singular six dvd mass).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.singular_six_dvd_mass`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.singular_six_dvd_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

All ordered strong path grids satisfy the complete maximal identity classification.

**Theorem 1.3 (not cmip width at least three).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.not_cmip_width_at_least_three`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.not_cmip_width_at_least_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

All ordered strong path grids satisfy the complete maximal identity classification.

**Theorem 1.4 (Gao–Li Conjecture 6.2).**

$$\forall (i: \mathbb{N}), (\forall (j: \mathbb{N}), ((2 \le i) \Rightarrow ((i \le j) \Rightarrow ((\forall (s: \operatorname{Fin}\left(i\right) \times \operatorname{Fin}\left(j\right)), (\operatorname{maximalIdentityAt}\left(i, j, s\right))) \Leftrightarrow ((i = 2) \land (j = 2 \lor \operatorname{Nat}.\operatorname{mod}\left(j, 3\right) = 1))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.gao_li_conjecture62` (`✓ std3`). ∎

*Resolves.* `Problems/gao-li-2020-conjecture-6-2` (proved) by `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.gao_li_conjecture62`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gao-li-2020-conjecture-6-2","declaration_gid":"D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.gao_li_conjecture62","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

For every natural i and j with 2 ≤ i ≤ j, complete maximal identity holds exactly when i = 2 and either j = 2 or j is congruent to 1 modulo 3. The width-two equivalence and the exclusion of all wider ordered grids give the two directions.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.gao_li_conjecture62`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.not_cmip_width_at_least_three`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.singular_column_weight_dvd_mass`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion.singular_six_dvd_mass`
- Dependency: [D5/S3/StatisticalMechanics/Sandpiles/GaoLiCriticalGroupUpper](GaoLiCriticalGroupUpper.md)
- Dependency: [D5/S3/StatisticalMechanics/Sandpiles/GaoLiGridLower](GaoLiGridLower.md)
- Dependency: [D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathWidthTwo](GaoLiStrongPathWidthTwo.md)
- Dependency: [D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideArithmetic](GaoLiWideArithmetic.md)
