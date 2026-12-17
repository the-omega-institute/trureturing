# Larger-box dyadic packing in dimension six

## Abstract

An explicit dyadic-difference packing in every dimension at least four gives 43 points in dimension six.

**Theorem 1.1 (Uniform packing in the integer zero-sum lattice).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.packing_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.packing_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

For d at least 3, prepend the negative coordinate sum to each tail. Use zero, every sign tail, and both signs of each exceptional tail with one coordinate 3 and all others −1. Distinct labels give distinct points, so the cardinality is 1 + 2ᵈ + 2d. Every coordinate lies in [−d, d]. For every ordered pair, the difference is a nonnegative power of two times a zero-sum vector with all coordinates at least −1 or all at most 1. Positive and negative exceptional points are handled in separate cases.

**Theorem 1.2 (An admissible 43-point set in dimension six).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.larger_box_six`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.larger_box_six` (`✓ std3`). ∎

*Resolves.* `Problems/genkin-2026-larger-box-six` (proved) by `D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.larger_box_six`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"genkin-2026-larger-box-six","declaration_gid":"D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.larger_box_six","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

Taking d = 5 gives a set of exactly 43 zero-sum integer vectors in [−5, 5]⁶ containing zero, with every pairwise difference in the dyadic difference set. This exceeds the paper’s reported 42 points in [−2, 2]⁶ and answers the six-dimensional clause of the question following Theorem 15.

## References

- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.larger_box_six`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.packing_spec`
