# The consecutive-length family in Gaiser–Zavhorodko Open Problem 5.2

## Abstract

The least forcing endpoint for l + 1 additive summands and l reciprocal summands is 3l(l + 1) for every l at least 5.

**Theorem 1.1 (The least forcing endpoint is 3l(l + 1)).**

Lean statement: `D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoConsecutive.exactEndpointConsecutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoConsecutive.exactEndpointConsecutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Collier Gaiser and Mykyta Zavhorodko (2026). *Off-diagonal Rado numbers for equations with unit fractions*. DOI: [10.48550/arXiv.2612.02949](https://doi.org/10.48550/arXiv.2612.02949). URL: <https://arxiv.org/abs/2612.02949v1>.

*Commentary.*

For each natural l at least 5, put k = l + 1. Every red and blue colouring of [1,3kl] gives either k red inputs whose sum is red or l blue inputs whose reciprocals sum to the reciprocal of a blue output. All inputs and the output belong to the interval, and repetitions are allowed. Every smaller endpoint admits a colouring avoiding both solutions.

Table 1 of arXiv:2612.02949v1 gives the adjacent cases (k,l) = (4,3) and (5,4), with endpoints 36 and 80. The formula for l at least 5 gives h = l − 2 in Open Problem 5.2. The question for arbitrary k greater than l remains open in general.

Below 3kl, colour [3,3k−1] red and the remaining entries blue. Every k-input red sum is at least 3k. A blue output denominator at least 3k has reciprocal at most 1/(3k), smaller than the sum of l reciprocals from the shorter interval. Every reciprocal input denominator exceeds the output denominator. For output 2, the inputs therefore all lie at or above 3k. For output 1, at most one input equals 2. The large inputs together contribute less than 1/2.

At 3kl, the repeated-entry equations force kx blue from red x and lx red from blue x whenever the multiples lie in range. A red a at most 3 would force ka blue, kla red, la blue and l²a red. Then l²a and l copies of a give a red sum with output kla. Thus 1, 2 and 3 are blue. Since l is then red, the least red integer m satisfies 4 ≤ m ≤ l. The cases m = 4 and m = 5 use reciprocal differences among the small blue entries.

For m at least 6, a blue pair a < b < m with 1/a − 1/b = 1/d forces d(l − 1) red when it lies in range. Choose three such differences with denominators D, u and v satisfying D = m + u + v and D ≤ 3m. For even m, a pair of consecutive integers gives D. For odd m at least 17, a pair of the form 2r and 2r + 4 with r odd gives D = r(r + 2). The five smaller odd m use explicit pairs. The red inputs u(l − 1), v(l − 1) and l − 1 copies of m sum to the red output D(l − 1).

## References

- Truth anchor: `D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoConsecutive.exactEndpointConsecutive`
- Dependency: [D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoThree](GaiserZavhorodkoThree.md)
