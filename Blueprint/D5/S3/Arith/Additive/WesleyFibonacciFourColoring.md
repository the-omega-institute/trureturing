# Three-term Fibonacci diffsequences in four colors

## Abstract

One four-coloring avoids monochromatic three-term Fibonacci diffsequences.

**Theorem 1.1 (One four-coloring for every initial interval).**

$$\exists c \in \mathbb{N} \to \mathbb{N},\; (\forall n \in \mathbb{N},\; (1 \le c\left(n\right)) \land (c\left(n\right) \le 4)) \land (\forall j \in \mathbb{N},\; 1 \le j \Rightarrow j \le 4 \Rightarrow \neg\operatorname{HasDiffSeq}\left(fibSet, \{n : \mathbb{N} \mid c\left(n\right) = j\}, 3\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/WesleyFibonacciFourColoring.result` (`✓ std3`). ∎

*Resolves.* `Problems/wesley-2025-three-term-fibonacci-diffsequence` (proved) by `D5/S3/Arith/Additive/WesleyFibonacciFourColoring.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wesley-2025-three-term-fibonacci-diffsequence","declaration_gid":"D5/S3/Arith/Additive/WesleyFibonacciFourColoring.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* William J. Wesley (2025). *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences*. DOI: [10.5281/zenodo.15091079](https://doi.org/10.5281/zenodo.15091079). URL: <https://math.colgate.edu/~integers/z29/z29.pdf>.

*Commentary.*

Wesley's arXiv:2211.05167v1, §4.3, Conjecture 11, p. 13, and INTEGERS 25 (2025), A29, §4.3, Conjecture 1, p. 16, give the statement “∆(F, 3; 4) = n(AP_F, 4; 2) = ∞.” Its first clause asserts that every finite interval [1,N] has an avoiding four-coloring. The theorem supplies a single natural-valued coloring with values 1 through 4. The predicate HasDiffSeq starts at a positive integer and allows independently chosen consecutive gaps from fibSet. Restricting the global color classes to [1,N] preserves avoidance.

Put λ = 2 − √5 and α = 1/4 − λ/2. The recurrence u₀ = 0, u₁ = 1, uₘ₊₂ = 4uₘ₊₁ + uₘ gives F₃ₘ = 2uₘ. An auxiliary recurrence with initial values 2 and 1 gives 4αuₘ + 2λᵐ = hₘ, with residues 1 at odd indices and 2 at even indices modulo 4. The fractional displacement of each uₘ for m ≥ 1 lies strictly between 1/4 and 1/2. A step of that size within a single half of the unit circle cannot wrap, and two such steps exceed the width of a half. Combining the half-circle color at ⌊n/2⌋ + 1 with the parity of n forces any monochromatic gaps to be even, so halving them reduces to the uₘ obstruction.

## References

- Truth anchor: `D5/S3/Arith/Additive/WesleyFibonacciFourColoring.result`
- Dependency: [D5/S1/Recurrence/LucasEvenDescent](../../../S1/Recurrence/LucasEvenDescent.md)
- Dependency: [D5/S1/Words/ReturnWords/GoldenArcFirstReturnCore](../../../S1/Words/ReturnWords/GoldenArcFirstReturnCore.md)
- Dependency: [D5/S3/Arith/Additive/FibonacciSuperAccessibility](FibonacciSuperAccessibility.md)
