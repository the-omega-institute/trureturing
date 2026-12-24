# Generating-function coefficients for unimodal compositions

## Abstract

Generating-function coefficients for unimodal compositions.

**Theorem 1.1 (Bivariate coefficient identity).**

Lean statement: `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula.card_unimodalFiber_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula.card_unimodalFiber_formula` (`✓ std3`). ∎

*Resolves.* `Problems/elizalde-deutsch-2021-unimodal-asymmetry` (proved) by `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula.card_unimodalFiber_formula`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"elizalde-deutsch-2021-unimodal-asymmetry","declaration_gid":"D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula.card_unimodalFiber_formula","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sergi Elizalde and Emeric Deutsch (2021). *The degree of asymmetry of sequences*. URL: <https://arxiv.org/abs/2107.06188v1>.

*Commentary.*

For total size n and degree k, the coefficient counts nonempty lists of positive parts that rise weakly to a peak and fall weakly afterward. The degree counts unequal mirrored pairs once.

Let P(a,b) enumerate the positive coordinatewise nondecreasing pair chains bounded by a and b. Let M(a,b) enumerate weakly increasing positive lists in [a,b]. Both series use z for size and t for asymmetry, with pair degree one for unequal coordinates.

The coefficient formula is the coefficient of t^k z^n in the sum over a ≥ 1 of (z^a + z^(2a)) P(a,a), plus twice the sum over 1 ≤ a < b of t z^(a+b) P(a,b) M(a,b−1). The first two terms count singleton and equal-pair residuals. Reversal gives the factor two for distinct endpoints. Each sum is finite at fixed n and k.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula.card_unimodalFiber_formula`
- Dependency: [D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients](Coefficients.md)
- Dependency: [D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Reconstruction](Reconstruction.md)
