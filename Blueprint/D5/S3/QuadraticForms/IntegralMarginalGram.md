# Exact integer categorical marginal fibers as literal PSD Gram fibers

## Abstract

IntegralMarginalGram

This module proves the actual real and integer complete-fiber equivalence, exact matching-slot inverse and rank/support relation for any positively graded finite integer incidence configuration. It consumes the protected FixedAlphabetMarkov owner maps and exactly-two primitive table theorem. Addition and all target dilations are preserved. The corresponding squared Euclidean-distance and general arbitrary-parameter spectrahedron extensions have written proofs and exact replays and are not claimed to be native in this module.

**Theorem 1.1 (Pair blocks preserve exact nonnegative intervals).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.pairBase_psd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.pairBase_psd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual real PSD matrix with fixed diagonal H and cross slot x minus H is congruent to the two diagonal eigenvalue lists 2x and 2(2H−x).

**Theorem 1.2 (Exact rank as cell count plus support).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.pairBase_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.pairBase_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For cells strictly below the upper cap the second diagonal list is everywhere nonzero, so actual matrix rank is the number of cells plus the support of the first list.

**Theorem 1.3 (Forced auxiliary Gram construction preserves and reflects PSD).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.augment_psd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.augment_psd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual coefficient stack has an explicit projection left inverse.

**Theorem 1.4 (Auxiliary vector sums do not increase rank).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.augment_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.augment_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The congruence with a full column rank coefficient stack and recovery both give rank inequalities, hence equality.

**Theorem 1.5 (Support-only observations force every auxiliary entry).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.augment_forced`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.augment_forced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The block elimination isolates auxiliary residuals. The observed norm and only the supporting base entries give zero residual diagonal, so PSD forces every residual row and column to vanish.

**Theorem 1.6 (Literal completion mask is the actual marginal equation).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.lift_mask_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.lift_mask_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The specified entries are individual Gram entries of the common sum and its margin-row sum vectors, with the original cross coordinates left free.

**Theorem 1.7 (Matching Gram slots recover every original cell).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.recover_lift`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.recover_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse reads the literal matching cross product and adds the fixed target height.

**Theorem 1.8 (Every PSD completion of the literal mask is the constructed full Gram).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.mask_forces_lift`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.mask_forces_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base block is recovered from matching entries. The auxiliary-sum forcing theorem eliminates all remaining unobserved freedom.

**Theorem 1.9 (Positive grading bounds all feasible cells by the target height).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.positive_grade_height`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.positive_grade_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original incidence equation and the positive grading give the uniform cap, making the second pair eigenvalue strictly positive at nonzero height.

**Theorem 1.10 (Complete PSD fiber equals the nonnegative real marginal fiber).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.real_fiber_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.real_fiber_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No matrix-rank constraint is introduced: literal observations and actual PSD exactly encode the original nonnegative linear fiber.

**Theorem 1.11 (Complete real Gram rank recovers support cardinality).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.real_fiber_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.real_fiber_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact inverse determines nonnegative cells, and the positive-height rank theorem applies to every completion.

**Theorem 1.12 (The target-indexed full Gram map is additive).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.lift_target_add`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.lift_target_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The height and every base block and auxiliary entry are linear across varying target margins.

**Theorem 1.13 (Literal prescribed coordinates commute with injective ring maps).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.mask_map_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.mask_map_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The mask is expressed in exact ring operations and finite sums, so integer-to-real cast preserves and reflects every prescribed entry.

**Theorem 1.14 (Complete integer PSD fiber is the actual nonnegative integer joint fiber).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_fiber_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.integer_fiber_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Real PSD forces the full lift while literal matching-slot recovery is integral; the ring-hom transport establishes both directions without a denominator loss.

**Theorem 1.15 (Every integral completion gives its unique original joint).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_fiber_unique`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.integer_fiber_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same full matrix is reconstructed by the recovered integral slots, which satisfy every actual original margin and nonnegativity.

**Theorem 1.16 (Integral Gram rank is cell count plus integer support).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.integer_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual cast real rank is controlled by the same integer support since casting preserves zero and nonzero.

**Theorem 1.17 (Complete integer fibers form an additive target-indexed family).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_completion_add`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.integer_completion_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Addition of two integer PSD completions corresponds to addition of the recovered nonnegative joint cells and targets.

**Theorem 1.18 (Every integer target dilation preserves the entire integer fiber).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_dilated_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.integer_dilated_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact equivalence holds for every nonnegative integer target scale, not just for normalized primitive targets.

**Theorem 1.19 (Signed marginal moves remain literal differences of matching slots).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.matching_move`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.matching_move` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No divisibility factor appears when transporting an individual cell difference.

**Theorem 1.20 (The actual categorical owner maps provide a unit positive grading).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.incidence_grade`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.incidence_grade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the first owner channel gives exactly one on each protected cell.

**Theorem 1.21 (Incidence matrix acts as all three actual protected marginals).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.incidence_mulVec`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.incidence_mulVec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matrix rows are precisely first, second and third owners of FixedAlphabetMarkov, and finite matrix sums equal its defined marginal functions.

**Theorem 1.22 (Exact integer PSD fiber for the actual three-channel categorical carrier).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.actual_marginal_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.actual_marginal_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full completion equivalence is instantiated on the protected owner maps, not an abstract marginal predicate.

**Theorem 1.23 (The protected primitive categorical fiber becomes a literal exactly-two integer PSD fiber).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.actual_primitive_two_completions`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.actual_primitive_two_completions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected exactly-two table theorem applies to recovered integer nonnegative cells and is transferred to complete Gram matrices.

**Theorem 1.24 (The two complete integer Gram matrices are distinct).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.actual_primitive_distinct`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.actual_primitive_distinct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Their matching-coordinate inverse recovers the distinct primitive positive and negative tables.

**Theorem 1.25 (Observed height is twice the original total mass).**

Lean statement: `D5/S3/QuadraticForms/IntegralMarginalGram.categorical_height`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/IntegralMarginalGram.categorical_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual unit grading identifies the height with the total of all integer cells, without an extra normalization.

## References

- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.actual_marginal_fiber`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.actual_primitive_distinct`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.actual_primitive_two_completions`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.augment_forced`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.augment_psd_iff`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.augment_rank`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.categorical_height`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.incidence_grade`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.incidence_mulVec`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_completion_add`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_dilated_fiber`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_fiber_iff`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_fiber_unique`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.integer_rank`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.lift_mask_iff`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.lift_target_add`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.mask_forces_lift`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.mask_map_iff`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.matching_move`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.pairBase_psd_iff`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.pairBase_rank`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.positive_grade_height`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.real_fiber_iff`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.real_fiber_rank`
- Truth anchor: `D5/S3/QuadraticForms/IntegralMarginalGram.recover_lift`
- Dependency: [D5/S3/Combinatorics/Probability/FixedAlphabetMarkov](../Combinatorics/Probability/FixedAlphabetMarkov.md)
