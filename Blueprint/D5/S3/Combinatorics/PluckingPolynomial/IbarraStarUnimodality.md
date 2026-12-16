# Unimodality of the delayed plucking polynomial of a plane star

## Abstract

The coefficients of the delayed plucking polynomial of every finite plane star with delays 1 or 2 are unimodal.

**Definition 1.1 (The delayed plucking polynomial of a star).**

Lean statement: `D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.starPlucking`

*Formalization.* `D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.starPlucking` (`✓ std3`).

*Citation.* Dionne Ibarra, Alex Landry, Gabriel Montoya-Vega, and Józef H. Przytycki (2023). *Exploring unimodality of the plucking polynomial with delay function*. URL: <https://arxiv.org/abs/2311.18059v1>.

*Commentary.*

Number the n rays of a plane star from right to left, starting at zero. Give each ray a natural-number delay. The root-only star has polynomial 1. For a nonempty star, sum over the rays whose delay is 1. Ray i contributes q to the power i times the polynomial after removing that ray. Each surviving ray stays in its induced order and its delay d becomes max(1, d − 1). An empty eligible set gives the zero polynomial.

This is the displayed recursion in Definition 1.7. Example 1.8 permits a pluck whenever a delay-one leaf is present, including when other leaves have larger delays.

**Theorem 1.2 (Conjecture 4.1 for every ordered star).**

Lean statement: `D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.starPlucking_coeff_unimodal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.starPlucking_coeff_unimodal` (`✓ std3`). ∎

*Resolves.* `Problems/ibarra-2023-star-plucking-unimodality` (proved) by `D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.starPlucking_coeff_unimodal`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ibarra-2023-star-plucking-unimodality","declaration_gid":"D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.starPlucking_coeff_unimodal","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dionne Ibarra, Alex Landry, Gabriel Montoya-Vega, and Józef H. Przytycki (2023). *Exploring unimodality of the plucking polynomial with delay function*. URL: <https://arxiv.org/abs/2311.18059v1>.

*Commentary.*

For every natural number n and every assignment of delays in {1, 2} to the n rays, there exists a natural coefficient index m. For all natural indices i ≤ j ≤ m the coefficient at i is at most that at j. For all m ≤ i ≤ j the coefficient at j is at most that at i. This includes the root-only star, either singleton delay, and the zero polynomial. The assignment may have any order.

For a nonempty star, the first pluck resets all surviving delays to 1. Summing over the first pluck yields the eligibility polynomial times the q-factorial of n − 1, as in Proposition 2.5.

For n ≥ 2, convolve first with the interval of length n − 1. The eligibility coefficients are nonnegative and supported at indices 0 through n − 1. The successive differences are nonnegative before the central step and nonpositive after it. Either sign at that step allows a peak. For any unimodal sequence, the difference across a uniform window of length r is the entering coefficient minus the coefficient r positions earlier. As the window crosses the peak this difference is nonincreasing, so each remaining q-integer factor preserves unimodality.

## References

- Truth anchor: `D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.starPlucking`
- Truth anchor: `D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.starPlucking_coeff_unimodal`
