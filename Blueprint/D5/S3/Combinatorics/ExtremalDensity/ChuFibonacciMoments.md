# Counting estimates for positive Fibonacci differences

## Abstract

Counting estimates for positive Fibonacci differences

**Definition 1.1 (Positive Fibonacci values).**

Lean statement: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.PositiveFib`

*Formalization.* `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.PositiveFib` (`✓ std3`).

*Citation.* Hùng Việt Chu (2026). *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*. DOI: [10.48550/arXiv.2612.25432](https://doi.org/10.48550/arXiv.2612.25432). URL: <https://arxiv.org/abs/2612.25432v1>.

*Commentary.*

Use the values of Nat.fib at indices at least two. This counts the value one once and excludes zero.

**Definition 1.2 (New differences at a point).**

Lean statement: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.freshDiff`

*Formalization.* `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.freshDiff` (`✓ std3`).

*Citation.* Hùng Việt Chu (2026). *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*. DOI: [10.48550/arXiv.2612.25432](https://doi.org/10.48550/arXiv.2612.25432). URL: <https://arxiv.org/abs/2612.25432v1>.

*Commentary.*

For a finite set B and an integer x, take Tₓ = (x − B) ∖ (B − B).

**Theorem 1.3 (Singleton total).**

Lean statement: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.first_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.first_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu (2026). *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*. DOI: [10.48550/arXiv.2612.25432](https://doi.org/10.48550/arXiv.2612.25432). URL: <https://arxiv.org/abs/2612.25432v1>.

*Commentary.*

If B consists of m positive Fibonacci values and W consists of r other integers, the sum of |Tₓ| over W is at least rm − 56r − 25m. A lost difference yields a triple a + b − c in W. The estimate counts triples by the size of their largest Fibonacci value.

**Theorem 1.4 (Unordered overlap total).**

Lean statement: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.increasing_overlap_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.increasing_overlap_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu (2026). *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*. DOI: [10.48550/arXiv.2612.25432](https://doi.org/10.48550/arXiv.2612.25432). URL: <https://arxiv.org/abs/2612.25432v1>.

*Commentary.*

For a positive Fibonacci set B and any set W of r integers, the sum of |Tₓ ∩ Tᵧ| over x < y in W is at most r(r−1)/2 + √(8r³)/2. The graph of positive Fibonacci distances controls the pairs with more than one representation. Reversal pairs the two ordered terms.

**Theorem 1.5 (Differences within the positive Fibonacci set).**

Lean statement: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.pure_difference_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.pure_difference_lower` (`✓ std3`). ∎

*Citation.* Hùng Việt Chu (2026). *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*. DOI: [10.48550/arXiv.2612.25432](https://doi.org/10.48550/arXiv.2612.25432). URL: <https://arxiv.org/abs/2612.25432v1>.

*Commentary.*

For a set B of m positive Fibonacci values, B − B has at least m² − 3m elements. Gaps between nonconsecutive Fibonacci indices identify the larger summand, and sign reversal supplies negative differences. Chu’s proof of Proposition 3.2 gives m² − 3m + 3 for m ≥ 1. The weaker bound also holds for the empty set.

## References

- Truth anchor: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.PositiveFib`
- Truth anchor: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.first_moment`
- Truth anchor: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.freshDiff`
- Truth anchor: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.increasing_overlap_le`
- Truth anchor: `D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments.pure_difference_lower`
