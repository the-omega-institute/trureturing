# Arbitrarily long blocks in the reflected candidate polynomial

## Abstract

For each positive natural K, one fixed arm parameter and reflected index give all K strict consecutive log-concavity violations in the specified rational polynomial for every sufficiently large path-copy parameter.

The reflected polynomial specializes Theorem 4.11(ii) at k=2, n=1 in Bautista-Ramos, Guillén-Galván and Gómez-Salgado, Linear recurrences for non-log-concave independence polynomials of trees. Its first term counts sets omitting the root v, with full seven-vertex paths, and its second counts sets containing v, with two three-vertex paths left by each middle-vertex deletion. The determinant estimate extends the five consecutive violations in the final paragraph of Section 4.4 to every positive K by fixing the arm count and taking all sufficiently large copy counts. See arXiv:2603.14204v1, pp. 10 and 12, DOI 10.1007/s00373-026-03054-4.

The exact exponent interpolation gives the coefficient polynomial in m for each fixed index r. Its degree bound is r and its coefficient there is b_r=(10^r+2^l·6^r)/r!. At positive index r=n+1 the determinant has degree at most 2r and coefficient b_(r−1)b_(r+1)−b_r^2 at that degree. The exact calculation, with t=2^l(3/5)^r, factors this coefficient as 10^(2r)/(r!^2(r+1)) times the bracket 4rt/15−(1+t)^2. Positivity of the bracket implies that the determinant has this exact degree and positive leading coefficient. Polynomial growth at infinity and the finite conjunction over the K indices give simultaneous eventual positivity.

**Definition 1.1 (Candidate reflected polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.reflectedPolynomial`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.reflectedPolynomial` (`✓ std3`).

*Citation.* César Bautista-Ramos, Carlos Guillén-Galván, Paulino Gómez-Salgado (2026). *Linear recurrences for non-log-concave independence polynomials of trees*. DOI: [10.1007/s00373-026-03054-4](https://doi.org/10.1007/s00373-026-03054-4). URL: <https://arxiv.org/abs/2603.14204v1>.

*Commentary.*

For every natural l,m, the rational polynomial is ((1+X)^l+X(2+X)^l)(1+10X+15X²+7X³+X⁴)^m+(2+X)^l(1+6X+11X²+6X³+X⁴)^m.

**Definition 1.2 (Determinant in the copy parameter).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.determinantPolynomial`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.determinantPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every natural l,n, take the exponent polynomial of the coefficient at index n times that at n+2, minus the square of that at n+1, using the exact interpolation of both terms of reflectedPolynomial.

**Theorem 1.3 (Exact coefficient at the determinant degree bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.determinant_top`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.determinant_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural l,n and r=n+1, the coefficient of degree 2r in determinantPolynomial(l,n) is 10^(2r)/(r!²(r+1)) times (4rt/15−(1+t)²), where t=2^l(3/5)^r in the rational numbers.

**Theorem 1.4 (Simultaneous eventual strict violations).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.eventually_consecutive_violations`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.eventually_consecutive_violations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive natural K, there exists a positive natural j such that eventually for natural m tending to infinity, for every h in Fin K, the square of the coefficient of reflectedPolynomial(15·5^K,m) at j+h is strictly smaller than the product of its coefficients at j+h−1 and j+h+1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.determinantPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.determinant_top`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.eventually_consecutive_violations`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.reflectedPolynomial`
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationParameters](ConsecutiveViolationParameters.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients](IndependencePowerCoefficients.md)
