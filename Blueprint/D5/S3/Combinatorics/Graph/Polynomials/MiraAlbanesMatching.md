# Mira–Albanés Conjecture 6.6

## Abstract

The uniform equation (13) determinant average at s equal to the imaginary unit has only real zeros for every finite simple graph.

**Theorem 1.1 (Real zeros of the averaged matching determinant).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching.result` (`✓ std3`). ∎

*Resolves.* `Problems/mira-albanes-matching-conjecture-6-6` (proved) by `D5/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mira-albanes-matching-conjecture-6-6","declaration_gid":"D5/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jhon Jader Mira-Albanés (2026). *On matching polynomials and matching matrices of graphs*. DOI: [10.48550/arXiv.2612.29742](https://doi.org/10.48550/arXiv.2612.29742). URL: <https://arxiv.org/abs/2612.29742v1>.

*Commentary.*

Use the monic fixed-degree all-map averages on successively larger label sets. Their evaluations converge to the equation (13) average over bijective labels. The fixed-degree lower bound passes to the pointwise limit and excludes every complex zero with nonzero imaginary part. The argument covers disconnected graphs directly. On the empty vertex type the average is one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching.result`
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial](AllMapMatchingPolynomial.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit](MatchingLabelLimit.md)
