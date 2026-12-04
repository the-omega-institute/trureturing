# Exponential generating function for 1122-avoiding Cayley words

## Abstract

Exponential generating function for 1122-avoiding Cayley words.

**Theorem 1.1 (The rational EGF at every degree).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution.avoidanceEGF_eq_paperEGF`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution.avoidanceEGF_eq_paperEGF` (`✓ std3`). ∎

*Resolves.* `Problems/song-2026-cayley-1122` (proved) by `D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution.avoidanceEGF_eq_paperEGF`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"song-2026-cayley-1122","declaration_gid":"D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution.avoidanceEGF_eq_paperEGF","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

For every natural number n, the coefficient of x to the n on the left is the original 1122 avoider count divided by n factorial. On the right put J(x) equal to the integral from zero to one of x divided by 1 minus x minus x squared times u times (1 minus u). The result is one half times the sum of 1 and exp((1 minus x/2) J(x)) divided by 1 minus x. The reciprocal has unit constant coefficient. Integrate each polynomial coefficient of the reciprocated series, then apply the formal exponential at a series of constant coefficient zero. The proof solves the threshold equation by degree induction and recovers all counts by the beta identity. The analytic arctangent, radius of convergence, and other patterns lie outside the Lean theorem.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution.avoidanceEGF_eq_paperEGF`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation](MaximumAvoidanceRefutation.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1122Integral](Song1122Integral.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1122Transfer](Song1122Transfer.md)
