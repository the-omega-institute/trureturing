# Subset Newton garbling

## Abstract

Subset Newton garbling

**Theorem 1.1 (Unique exact labelled subset transport mass).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.weighted_garbling_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.weighted_garbling_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every weighted subset transport satisfying the exact labelled incidence equations has entries forced by Newton forward differences, not merely those that are permutation invariant. The interval is reduced to an actual finite powerset and the existing Gregory-Newton expansion.

**Theorem 1.2 (Complete finite weighted subset transport criterion).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.weighted_subset_garbling_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.weighted_subset_garbling_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existence of a nonnegative inclusion-supported weighted transport is equivalent to nonnegative forward differences at the common minimum observed size. Actual labelled row sums follow from the zeta weight identity and triangular uniqueness, including zero source rows.

**Theorem 1.3 (Complete real stochastic subset Blackwell criterion).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.subset_stochastic_garbling_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.subset_stochastic_garbling_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For actual finite labelled masks, an arbitrary real row-stochastic postprocessing satisfies the scaled channel equations exactly if and only if the Newton coefficients of the normalization ratio are nonnegative. The proof derives the inclusion support rather than assuming it and normalizes the forced mass only on positive source rows. Zero rows are given a lawful arbitrary output.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.subset_stochastic_garbling_iff`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.weighted_garbling_unique`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling.weighted_subset_garbling_iff`
