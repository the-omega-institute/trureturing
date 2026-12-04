# The 64-box lower bound in dimension six

## Abstract

The 64-box lower bound in dimension six

Write xₖ for the number of occurrences with k two-element sides. Counting volume gives 1458 total incidences. Under the assumption of at most 63 occurrences, White's inequality gives 110x₀ + 86x₁ + 56x₂ + 24x₃ + 32x₆ ≤ 603. The budget gives x₀ ≤ 5, and signed incidence modulo four makes x₀ even, leaving 0, 2 or 4. Coordinate avoidance excludes the point-free profiles and the two-point profile with no one-test boxes. For the remaining profiles, choose a coordinate line on which every low box has a singleton side in the varying coordinate and the active two-test count is constant. The three signed low-box color bins must each be 2 modulo 4, so their total unsigned weight is at least six. The profile cost budget and the color choices bound that weight below six. Indexing the entries of a list representative of a multiset preserves both its cardinality and every containment count. The 64-box proof follows the prior symbolic signed-incidence and avoidance argument, using a three-bin line argument for the last two- and four-point profiles. This proves the six-dimensional case of White's ternary exact double-cover conjecture. White's 81-box construction gives the upper end of the interval 64 to 81 for the minimum.

**Theorem 1.1 (Indexed exact double covers).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.f6_ge_64`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.f6_ge_64` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

For every finite index type and family of proper boxes in the ternary six-cube, exact double coverage implies that the index type has at least 64 elements.

**Theorem 1.2 (Multiset exact double covers).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.multiset_f6_ge_64`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.multiset_f6_ge_64` (`✓ std3`). ∎

*Resolves.* `Problems/white-2026-ternary-six-cube-double-covers` (proved) by `D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.multiset_f6_ge_64`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"white-2026-ternary-six-cube-double-covers","declaration_gid":"D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.multiset_f6_ge_64","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

For every finite multiset of proper boxes in the ternary six-cube, if each point belongs to exactly two occurrences, the multiset cardinality is at least 64.

## References

- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.f6_ge_64`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.multiset_f6_ge_64`
- Dependency: [D5/S3/Combinatorics/TernaryDoubleCover/BoxModel](BoxModel.md)
- Dependency: [D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity](PlaneRigidity.md)
- Dependency: [D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence](SignedIncidence.md)
- Dependency: [D5/S3/Combinatorics/TernaryDoubleCover/WhiteInequality](WhiteInequality.md)
