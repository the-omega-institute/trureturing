# A counterexample to anti-unimodal delay plucking

## Abstract

An eight-edge plane rooted tree with anti-unimodal delays refutes Ibarra et al.'s Open Problem 4.2.

**Definition 1.1 (Open Problem 4.2).**

Lean statement: `D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.claim`

*Formalization.* `D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.claim` (`✓ std3`).

*Citation.* Dionne Ibarra, Alex Landry, Gabriel Montoya-Vega, and Józef H. Przytycki (2023). *Exploring unimodality of the plucking polynomial with delay function*. URL: <https://arxiv.org/abs/2311.18059v1>.

*Commentary.*

For every finite plane rooted tree and every assignment of positive integer delays to its leaves, read the delays in left-to-right order. If the delays weakly decrease to a valley and then weakly increase, the claim asks for a coefficient peak from degree zero through the degree of the delayed plucking polynomial. The coefficients must weakly increase up to that peak and weakly decrease thereafter. A valley or peak can occur at an endpoint.

The source gives the root-only tree polynomial 1. The displayed sum in Definition 1.7 and the mixed-delay Example 1.8 specify the deletion rule for a nonempty tree. Each leaf of delay one contributes the polynomial after its removal multiplied by q raised to the number of edges to the right of its path to the root. A surviving leaf of delay d gets delay max(1, d − 1), and a newly exposed leaf gets delay one. A nonempty tree with no eligible leaf contributes zero.

**Theorem 1.2 (The strict coefficient dip).**

Lean statement: `D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.result` (`✓ std3`). ∎

*Resolves.* `Problems/ibarra-2023-open-problem-4-2` (refuted) by `D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ibarra-2023-open-problem-4-2","declaration_gid":"D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dionne Ibarra, Alex Landry, Gabriel Montoya-Vega, and Józef H. Przytycki (2023). *Exploring unimodality of the plucking polynomial with delay function*. URL: <https://arxiv.org/abs/2311.18059v1>.

*Commentary.*

At the root r, place the chain r–x–a to the left of r–y–z. At z, place z–u–b to the left of z–v–c. Assign delays 1, 1, 3 to a, b, c from left to right. These delays are anti-unimodal with a valley at the left endpoint.

In first-child, next-sibling form, the exponent of each pluck is the sum of the sizes of the right sibling forests along the path. The Lean model constructs the polynomial by summing one monomial for each complete plucking order, with its total exponent. For this witness, the proof computes that the coefficients at degrees 10, 11 and 12 are respectively 8, 7 and 8.

The coefficient at degree 12 is nonzero, so all three indices lie in the coefficient range. A peak at degree 11 or later would require 8 ≤ 7 on the increasing side. A peak before degree 11 would require 8 ≤ 7 on the decreasing side.

## References

- Truth anchor: `D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.claim`
- Truth anchor: `D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.result`
