# Blattner Conjecture 5.3

## Abstract

For all dyadic-minus-one path sizes at level at least four, the quadratic sign words have the conjectured count and cubic degree and its zero multiplicity are excluded.

**Theorem 1.1 (The count, the cubic exclusion and zero multiplicity).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture.result` (`✓ std3`). ∎

*Resolves.* `Problems/blattner-quadratic-cubic-continuants` (proved) by `D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"blattner-quadratic-cubic-continuants","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Marcel Blattner (2026). *Nilpotent tridiagonal matrices with entries in {-1,0,1}*. DOI: [10.48550/arXiv.2611.28952](https://doi.org/10.48550/arXiv.2611.28952). URL: <https://arxiv.org/pdf/2611.28952v1>.

*Commentary.*

For each natural K at least four, put m = 2^K - 1. Count ordered sign words of length m - 1. The integer matching polynomial starts at 1 on zero and one vertices and adds the last edge weight times X times the two-vertex deletion at each step.

Exactly 3 times 2^(K - 1) words have degree two, and every word avoids degree three. Edge signs 1 and -1 correspond to matrix entries 1 and i. The matrix has zero diagonal and opposite off-diagonals. Its zero eigenvalue has algebraic multiplicity m minus twice the degree of the matching polynomial. Therefore multiplicity m - 6 is excluded.

For the count, the zero residue class and the two quadratic residue classes each contribute 2^(K - 1). For the exclusion, modular coefficient certificates handle K = 4, 5 and the remaining quadratic label at K = 6. For K at least seven, the proof excludes all but the ordinary fold with nonzero defects, then rules out that case by trace and root bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture.result`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicFoldExclusion](BlattnerCubicFoldExclusion.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSquareCount](BlattnerSquareCount.md)
