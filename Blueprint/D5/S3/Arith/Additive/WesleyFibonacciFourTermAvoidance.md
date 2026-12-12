# Wesley's four-term Fibonacci-gap conjecture

## Abstract

A rotation coloring avoids four-term arithmetic progressions with positive Fibonacci common difference.

**Theorem 1.1 (One two-coloring for the naturals and every initial interval).**

$$\exists c \in \mathbb{N} \to \operatorname{Fin}\left(2\right),\; (\forall j \in \operatorname{Fin}\left(2\right),\; \neg\operatorname{HasAP}\left(\operatorname{fibSet}, \{n : \mathbb{N} \mid c\left(n\right) = j\}, 4\right)) \land (\forall N \in \mathbb{N},\; \forall j \in \operatorname{Fin}\left(2\right),\; \neg\operatorname{HasAP}\left(\operatorname{fibSet}, \{n : \mathbb{N} \mid \exists hn \in n \in \operatorname{Set}.\operatorname{Icc}\left(1, N\right),\; c\left(n\right) = j\}, 4\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.two_coloring` (`✓ std3`). ∎

*Resolves.* `Problems/wesley-2025-four-term-fibonacci-gap` (proved) by `D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.two_coloring`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wesley-2025-four-term-fibonacci-gap","declaration_gid":"D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.two_coloring","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* William J. Wesley (2025). *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences*. DOI: [10.5281/zenodo.15091079](https://doi.org/10.5281/zenodo.15091079). URL: <https://math.colgate.edu/~integers/z29/z29.pdf>.

*Commentary.*

The second conjunct of Conjecture 1 in §4.3 asserts that n(AP_F, 4; 2) is infinite. One coloring of the naturals with palette Fin 2 supplies both the global color classes and their restrictions to [1,N] for all natural N, including the empty interval at N = 0. The predicate HasAP asks for a positive start and a single gap in fibSet, with all four terms in the displayed color class. The gap set contains exactly the positive Fibonacci values.

Let φ be the golden ratio and let α = (2 + φ)/5. The coloring uses the half-open intervals [0,1/2) and [1/2,1) for the fractional part of αn. The residues of 2Fₘ + Fₘ₊₁ modulo 5 repeat as 1, 3, 4, 2 starting at m = 0. The conjugate power estimate for m ≥ 4, together with the separate checks at m = 1, 2, 3, puts every positive-index Fibonacci phase δ strictly between 1/6 and 5/6.

Two successive phases in the same half differ by δ if the step does not wrap and by δ − 1 if it wraps. The half-open endpoints force δ < 1/2 in the first case and δ > 1/2 in the second, so a fixed gap forces one case throughout. Three steps then give a displacement in absolute value greater than 1/2, which exceeds the distance between any two points in a color interval. A progression of one color in [1,N] would also lie in that global color class. The restriction therefore gives the finite-interval result.

## References

- Truth anchor: `D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.two_coloring`
- Dependency: [D5/S3/Arith/Additive/FibonacciSuperAccessibility](FibonacciSuperAccessibility.md)
