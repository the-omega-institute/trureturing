# Fibonacci discrepancy in sum-dominant sets

## Abstract

The asymptotic non-Fibonacci fraction exceeds Chu's proposed sharpness threshold.

**Definition 1.1 (The sharpness equality in Question 3.3).**

$$claim = (beta = 1 - alpha0)$$

*Formalization.* `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.claim` (`✓ std3`).

*Citation.* Hùng Việt Chu (2026). *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*. DOI: [10.48550/arXiv.2612.25432](https://doi.org/10.48550/arXiv.2612.25432). URL: <https://arxiv.org/abs/2612.25432v1>.

*Commentary.*

The set F contains zero and each positive Fibonacci value once. The quantity β(F) is the infimum of liminf |Aₙ ∖ F|/|Aₙ| over all sequences of nonempty finite integer sets with |Aₙ+Aₙ| > |Aₙ−Aₙ| at each n and |Aₙ| tending to infinity. The number α₀ is the unique root in (0,1) of α₀²(2−α₀)=1/2.

**Theorem 1.2 (Refutation of the sharpness equality).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.result` (`✓ std3`). ∎

*Resolves.* `Problems/chu-2026-fibonacci-discrepancy-sharpness` (refuted) by `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chu-2026-fibonacci-discrepancy-sharpness","declaration_gid":"D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu (2026). *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*. DOI: [10.48550/arXiv.2612.25432](https://doi.org/10.48550/arXiv.2612.25432). URL: <https://arxiv.org/abs/2612.25432v1>.

*Commentary.*

Second-order inclusion–exclusion retains the full singleton total and subtracts the unordered overlap total. Uniform finite error bounds imply that every admissible sequence has limit inferior at least √2−1. The positive-Fibonacci count differs from the count in F by at most one because of zero. Base-29 digit products of Chu's eight-element example witness a nonempty infimum domain. Since 1−α₀ < √2−1, this refutes the proposed equality. The value of β(F) and Question 3.4 are outside this resolution.

## References

- Truth anchor: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.claim`
- Truth anchor: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.result`
- Dependency: [D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments](ChuFibonacciMoments.md)
