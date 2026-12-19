# Kernel multiplication and fraction-field rank

## Abstract

The kernel multiplication property at all localizations of a torsion-free module over a domain is determined by its fraction-field rank.

**Definition 1.1 (Kernel multiplication).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationRank.IsKM`

*Formalization.* `D5/S3/Algebra/KernelMultiplicationRank.IsKM` (`✓ std3`).

*Citation.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

Definition 2.1 requires that every R-linear endomorphism f of M have kernel equal to I times M for some ideal I of R. The ideal multiple is the submodule I acting on the top submodule.

**Theorem 1.2 (Zero and injective endomorphisms).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationRank.isKM_of_zero_or_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationRank.isKM_of_zero_or_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

If each endomorphism is zero or injective, its kernel is the full module or the zero submodule. The unit ideal and zero ideal give the corresponding ideal multiples. Proposition 4.6 (pp. 4–5) uses this principle to prove KM and Rickart sufficiency for nonzero torsion-free rank-one modules over integral domains.

**Theorem 1.3 (Criterion for every localization).**

Lean statement: `D5/S3/Algebra/KernelMultiplicationRank.all_localizations_km_iff_fraction_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KernelMultiplicationRank.all_localizations_km_iff_fraction_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Violeta Leoreanu-Fotea and Amor Hasić (2026). *Kernel Multiplication Modules*. DOI: [10.48550/arXiv.2612.19297](https://doi.org/10.48550/arXiv.2612.19297). URL: <https://arxiv.org/abs/2612.19297v1>.

*Commentary.*

Let R be an integral domain and M a torsion-free R-module. All module localizations at multiplicative sets avoiding zero are KM over their respective localized rings if and only if the dimension over the fraction field of R of the full fraction localization of M is at most one. The dimension is cardinal rank, allowing arbitrary dimension and including the zero module.

For necessity, the full fraction localization is a vector space. The proof adapts Corollary 5.6 directly: if a basis has distinct indices, projection onto one basis vector has nonzero proper kernel. A nonzero endomorphism of a torsion-free KM module must be injective, since a nonzero ideal element acting on a vector with nonzero image would contradict torsion-freeness.

For sufficiency, localization preserves cardinal rank and torsion-freeness. Proposition 4.6 gives the nonzero rank-one case by extending endomorphisms to the fraction field, and rank zero gives the zero module. The Lean proof uses a direct independent-pair argument covering rank at most one. A vector with nonzero image and a nonzero vector in the kernel would be linearly independent, since applying the endomorphism to a linear dependence forces the first coefficient to vanish and torsion-freeness then forces the second coefficient to vanish. Rank at most one excludes such a pair.

Combining the rank-one sufficiency of Proposition 4.6, the zero-module case, preservation under localization, and the field criterion of Corollary 5.6 yields the all-localizations equivalence for the torsion-free domain subclass of Section 11, Problem 1. Modules with torsion and rings with zero divisors require other analysis.

## References

- Truth anchor: `D5/S3/Algebra/KernelMultiplicationRank.IsKM`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationRank.all_localizations_km_iff_fraction_rank`
- Truth anchor: `D5/S3/Algebra/KernelMultiplicationRank.isKM_of_zero_or_injective`
