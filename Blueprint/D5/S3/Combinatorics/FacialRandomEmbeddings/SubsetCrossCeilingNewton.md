# Exact degree-restricted Newton cone for actual stochastic subset comparison

## Abstract

Ordered cross-ceiling subset Newton criterion

**Theorem 1.1 (Complete finite Newton criterion with a ceiling-difference cutoff).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_newton_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_newton_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the ordered support minima and ceilings and with the source ceiling below the total label count, actual real stochastic subset garbling on all common feasible latent sizes is equivalent to nonnegative Newton coefficients of the completed ratio up to the ceiling difference and zero coefficients at every higher observable order. The proof extends the unavailable source sizes by zero weighted mass, directly consumes the existing labelled weighted/stochastic Newton theorem, and forces the higher coefficients to vanish from actual zero source rows and Gregory-Newton shift positivity. The separate written support argument forces the ordered bounds.

**Theorem 1.2 (Actual quotient polynomial witness on every cardinality).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_quotient_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_quotient_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact finite Newton cone constructs a falling-Pochhammer polynomial of degree at most the ceiling difference, evaluating to the completed normalization ratio on each actual target-feasible cardinality. It satisfies the required normalization identity on every labelled subset, including zero-mass source-infeasible cardinalities.

**Theorem 1.3 (Exact divisibility of actual subset normalizer polynomials).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_polynomial_quotient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_polynomial_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual feasible ordered-bound cross-ceiling garbling forces an exact polynomial factorization of the literal cardinal normalizers. The quotient is the explicit degree-bounded Newton polynomial, and the proof uses every labelled cardinality and exact polynomial interpolation rather than an approximate fit. The complete converse is supplied by the preceding finite Newton criterion; the separate physical schedule specialization and forced support-order argument retain their written scope.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_newton_iff`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_polynomial_quotient`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton.actual_ordered_cross_ceiling_quotient_witness`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCeilingGarbling](SubsetCeilingGarbling.md)
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling](SubsetNewtonGarbling.md)
