# Antipodal Gram completion

## Abstract

What rank is required by a finite antipodal Gram sample?

Index two copies of a finite sample by a sum type. Simultaneous swap exchanges the copies, so the matrix has the observed block A on both diagonals and the opposite block B on both off-diagonals.

**Theorem 1.1 (Rank in sum and difference coordinates).**

Lean statement: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.paired_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.paired_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over any field with 2 ≠ 0, the rank of [[A, B], [B, A]] is the sum of the ranks of A + B and A − B. These two terms count independent image directions on vectors fixed and negated by the swap, respectively. The sum-and-difference matrix H satisfies H² = 2I and sends the paired matrix by congruence to 2 times the block diagonal with those two blocks. Invertibility and diagonal-block rank additivity give the formula. This includes characteristic three and the empty sample. In characteristic two, take one index and A = B = [1]. The paired all-ones matrix has rank one, while both A + B and A − B vanish.

**Theorem 1.2 (Rank of the canonical opposite block).**

Lean statement: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.canonical_completion_psd_rank_all`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.canonical_completion_psd_rank_all` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the field be linearly ordered with trivial star. Write J for the all-ones matrix and C = 2A − J for the contrast. If C is positive semidefinite, the paired matrix with B = J − A is positive semidefinite. Its sum block is J, whose quadratic form is the square of the coordinate sum, and its difference block is C. Invertible congruence and scaling by a positive factor preserve positivity. The rank is rank C plus min(1, number of indices). On an empty sample both summands vanish. Positivity and exact rank here require only the assumption on C.

**Theorem 1.3 (Recovery at rank at most three).**

Lean statement: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.rank_three_completion_recovery_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.rank_three_completion_recovery_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over the same ordered field, assume A has diagonal one and entries in [0, 1]. A completion has the paired block form, is positive semidefinite, has nonnegative entries in both blocks, and has zero diagonal in B. Positive semidefiniteness supplies symmetry. Such a completion has rank at most three exactly when B = J − A and C is positive semidefinite of rank at most two. In the forward direction, P = A + B and Q = A − B are positive semidefinite with unit diagonals and |Qᵢⱼ| ≤ Pᵢⱼ. At least one has rank at most one. Its two-point minors have determinant zero, so all its entries have absolute value one. Testing P at the two coordinates with vector (1, −Pᵢⱼ) gives 1 − Pᵢⱼ² ≥ 0, and the domination forces P = J in either case. Thus Q = C. On a nonempty sample J uses one rank, and on an empty sample C has rank zero. Conversely, the canonical matrix has the required rank and positivity, and the entry bounds and diagonal of A give the remaining completion conditions.

**Theorem 1.4 (The strict half-split has minimum rank four).**

Lean statement: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.halfSplit_minimum_rank_four`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.halfSplit_minimum_rank_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a symmetric three-point block with diagonal one and readings t, (1 + d)/2, (1 − d)/2 at (0, 1), (0, 2), (1, 2), respectively. If 0 < t and d² < 1 − t, then t < 1 and |d| < 1, so the entries lie in [0, 1]. The contrast has diagonal one and off-diagonal readings 2t − 1, d, −d in the same order. Its quadratic form at x is t(x₀ + x₁)² + (1 − t − d²)(x₀ − x₁)² + (x₂ + d(x₀ − x₁))². This proves positivity over the ordered field. For a unit-diagonal symmetric three-point matrix with off-diagonal entries a, b, c, determinant expansion gives 1 + 2abc − a² − b² − c². Substitution gives 4t(1 − t − d²) > 0, so the contrast has rank three. The canonical completion adds one rank, and the rank-three recovery criterion excludes every completion of rank at most three.

**Theorem 1.5 (A six-point lower bound by right translation).**

Lean statement: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.rank_ge_four_of_strict_half_split`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.rank_ge_four_of_strict_half_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K on an additive monoid take values in the same ordered field. Assume K is invariant under simultaneous right translation, has nonnegative entries and unit diagonal, and every finite tuple has a positive semidefinite Gram matrix of rank at most r. Suppose q + q = 0 and K(0, q) = 0. Take three probe points pᵢ commuting with q whose readings form a strict half-split. Sample pᵢ and pᵢ + q. Right translation by q swaps these copies, and translating (0, q) by pᵢ gives the opposite zero because q commutes with pᵢ. If r ≤ 3, the centered three-point block has rank at most two and determinant zero, but its strict half-split determinant is positive. Hence r ≥ 4.

Attaining this bound on an entire carrier is a separate extension problem. For the strict character family on C₆ × ℤ, the corresponding upper bound comes from a kernel with four explicit feature coordinates on that carrier.

## References

- Truth anchor: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.canonical_completion_psd_rank_all`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.halfSplit_minimum_rank_four`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.paired_rank`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.rank_ge_four_of_strict_half_split`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/AntipodalGramCompletion.rank_three_completion_recovery_iff`
- Dependency: [D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/GraphStateArticulation](../../Quantum/Entanglement/StabilizerMultiEntropy/GraphStateArticulation.md)
