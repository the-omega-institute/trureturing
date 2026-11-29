# Dirichlet Polynomial Moment

## Abstract

Finite weighted Jacobi polynomial second moment

**Theorem 1.1 (Weighted Jacobi polynomial second moment).**

Lean statement: `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DirichletPolynomialMoment.sum_sq_jacobiPolynomial_le`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DirichletPolynomialMoment.sum_sq_jacobiPolynomial_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be any finite set of positive integers, u any complex coefficients, and X a natural number. Sum the squared modulus of the polynomial ∑_{n ∈ S} u(n) J(−d | n) over the integers X < d ≤ 2X.

Each ordered pair (n, m) in S × S contributes at most X |u(n)u(m)| to the bound if nm or 2nm is a square. Every other pair contributes at most 4 √(nm) (1 + log(nm)) |u(n)u(m)|.

Expanding against the complex conjugate and multiplying the Jacobi symbols reduces each pair to a character sum with denominator nm. The resonant sum uses the X terms of the interval. For the other pairs, norm_sum_jacobiSym_le bounds the two prefixes at X and 2X.

## References

- Truth anchor: `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DirichletPolynomialMoment.sum_sq_jacobiPolynomial_le`
- Dependency: [D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/ZeroFreeTwist](ZeroFreeTwist.md)
