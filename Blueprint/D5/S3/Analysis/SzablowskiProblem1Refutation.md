# Refutation of Szabłowski’s Problem 1

## Abstract

An admissible Askey–Wilson generating series has no polynomial first Jackson quotient.

**Definition 1.1 (The polynomial family in Problem 1).**

Lean statement: `D5/S3/Analysis/SzablowskiProblem1Refutation.claim`

*Formalization.* `D5/S3/Analysis/SzablowskiProblem1Refutation.claim` (`✓ std3`).

*Citation.* Paweł J. Szabłowski (2012). *On peculiar properties of generating functions of some orthogonal polynomials*. DOI: [10.1088/1751-8113/45/36/365207](https://doi.org/10.1088/1751-8113/45/36/365207). URL: <https://arxiv.org/pdf/1204.0972v2#page=8>.

*Commentary.*

Section 3, Problem 1 asks for a polynomial family in x satisfying a three-term recurrence and the Jackson derivative identity at every order. Use the real interval [−1, 1], the generating-series range |t| < 1, the q-Pochhammer factors and the normalization of (1.6). The identity is asserted wherever its series and coefficient divisions are defined. At zero the iterate uses the power-series value supplied by Remark 3.

**Theorem 1.2 (Generating value for the order-one witness).**

Lean statement: `D5/S3/Analysis/SzablowskiProblem1Refutation.witness_generating_half`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/SzablowskiProblem1Refutation.witness_generating_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paweł J. Szabłowski (2012). *On peculiar properties of generating functions of some orthogonal polynomials*. DOI: [10.1088/1751-8113/45/36/365207](https://doi.org/10.1088/1751-8113/45/36/365207). URL: <https://arxiv.org/pdf/1204.0972v2#page=8>.

*Commentary.*

The recurrence uses the printed coefficient dₙ in (1.5) away from (n, q) = (0, 0). At n = 0 and q ≠ 0, the factor q⁻¹(1 − 1 − q) equals −1, so d₀ is a + b + c − abc. Lean uses the unique punctured limit to fill d₀ at q = 0 and evaluate it for the witness.

Take q = 0, a = b = 1/2 and c = d = −1/2. Equations (1.5) and (1.6) give the first four terms 1, 2x, 4x² − 25/16 and 8x³ − 5x, with the free recurrence Aₙ₊₁ = 2xAₙ − Aₙ₋₁ for n at least 3. The degree-one correction in (1.6) is −5/8.

On |x| ≤ 1/4 the terms weighted by (1/2)ⁿ are bounded in absolute value by (3/4)ⁿ. Summing the weighted recurrence gives F(x, 1/2) = (x + 55)/(64(5/4 − x)). The t = 0 series is 1.

**Theorem 1.3 (The first Jackson derivative has no polynomial factor).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/SzablowskiProblem1Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/szablowski-2012-problem-1` (refuted) by `D5/S3/Analysis/SzablowskiProblem1Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"szablowski-2012-problem-1","declaration_gid":"D5/S3/Analysis/SzablowskiProblem1Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Paweł J. Szabłowski (2012). *On peculiar properties of generating functions of some orthogonal polynomials*. DOI: [10.1088/1751-8113/45/36/365207](https://doi.org/10.1088/1751-8113/45/36/365207). URL: <https://arxiv.org/pdf/1204.0972v2#page=8>.

*Commentary.*

Set t = 1/2 at the witness parameters. The order-one identity would imply (x + 55) P(x) = 130x − 50 on |x| ≤ 1/4, since D₀F at t = 1/2 is 2(F(x, 1/2) − F(x, 0)). Polynomial identity extends the cleared equality to all real x. At x = −55 it is impossible. Every family in Problem 1 would supply such a polynomial.

## References

- Truth anchor: `D5/S3/Analysis/SzablowskiProblem1Refutation.claim`
- Truth anchor: `D5/S3/Analysis/SzablowskiProblem1Refutation.result`
- Truth anchor: `D5/S3/Analysis/SzablowskiProblem1Refutation.witness_generating_half`
