# Shifted Jacobi coefficients and endpoints

## Abstract

The shifted Jacobi polynomial for the weight q^a on the unit interval.

**Theorem 1.1 (The coefficient of every monomial).**

Lean statement: `D5/S3/Analytic/ShiftedJacobi.coeff_shiftedJacobi`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedJacobi.coeff_shiftedJacobi` (`✓ std3`). ∎

*Citation.* NIST Digital Library of Mathematical Functions (2010). *DLMF Chapter 18, classical Jacobi polynomials*. URL: <https://dlmf.nist.gov/18>.

*Commentary.*

For natural degree ell, weight exponent a and index i, the coefficient of q^i in Q is (-1)^i times choose(ell,i) times choose(ell+a+i,ell). In particular, Q(0)=choose(ell+a,ell) and the leading coefficient is (-1)^ell times choose(2ell+a,ell). At a=0 the definition reduces to Mathlib's shifted Legendre polynomial.

**Theorem 1.2 (Polynomial Rodrigues identity).**

Lean statement: `D5/S3/Analytic/ShiftedJacobi.shiftedJacobi_rodrigues`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedJacobi.shiftedJacobi_rodrigues` (`✓ std3`). ∎

*Citation.* NIST Digital Library of Mathematical Functions (2010). *DLMF Chapter 18, classical Jacobi polynomials*. URL: <https://dlmf.nist.gov/18>.

*Commentary.*

The ell-th polynomial derivative of q^(ell+a)(1-q)^ell equals ell! times q^a Q. The equality holds over the integers for every natural ell and a. It gives the Rodrigues normalization in the coordinate q=(1-x)/2, including the endpoint q=0. [Reviewed weighted Jacobi calculation](https://github.com/the-omega-institute/trureturing-books/issues/10415#issuecomment-7689263029).

**Theorem 1.3 (Endpoint value at one).**

Lean statement: `D5/S3/Analytic/ShiftedJacobi.shiftedJacobi_eval_one`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedJacobi.shiftedJacobi_eval_one` (`✓ std3`). ∎

*Citation.* NIST Digital Library of Mathematical Functions (2010). *DLMF Chapter 18, classical Jacobi polynomials*. URL: <https://dlmf.nist.gov/18>.

*Commentary.*

For every natural ell and a, Q(1)=(-1)^ell. Reflect the Rodrigues primitive at one and read its coefficient of degree ell at zero.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedJacobi.coeff_shiftedJacobi`
- Truth anchor: `D5/S3/Analytic/ShiftedJacobi.shiftedJacobi_eval_one`
- Truth anchor: `D5/S3/Analytic/ShiftedJacobi.shiftedJacobi_rodrigues`
