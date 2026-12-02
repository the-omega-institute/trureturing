# Exact polynomial dependence on the exponent

## Abstract

For arbitrary rational polynomials H and Q and natural index r, the coefficient of X^r in H(1+XQ)^m is an exact polynomial in the natural exponent m. Its degree is at most r and its coefficient at degree r is H(0)Q(0)^r/r!.

Expand the power by the binomial theorem. The term with index q has coefficient zero when q exceeds r, since it contains X^q. For q at most r its contribution is choose(m,q) times the coefficient of X^(r−q) in H Q^q. The descending Pochhammer polynomial divided by q! evaluates to choose(m,q), including the case m<q. Only the term q=r can contribute to degree r in the exponent variable.

**Definition 1.1 (Falling-factorial interpolation).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.exponentPolynomial`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.exponentPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every H,Q in the rational polynomial ring and r in the natural numbers, sum C((H Q^q).coeff(r−q)/q!) times the descending Pochhammer polynomial of order q over q=0 through r. Here C inserts a rational constant into the polynomial ring of the exponent variable.

**Theorem 1.2 (Exact natural-exponent evaluation).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.eval_exponentPolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.eval_exponentPolynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all rational polynomials H,Q and natural r,m, evaluating exponentPolynomial(H,Q,r) at the rational image of m gives the coefficient of degree r in H(1+XQ)^m. All natural exponents are included.

**Theorem 1.3 (Degree bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.natDegree_exponentPolynomial_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.natDegree_exponentPolynomial_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all rational polynomials H,Q and natural r, the natural degree of exponentPolynomial(H,Q,r) is at most r, including when the highest coefficient vanishes.

**Theorem 1.4 (Coefficient at the degree bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.coeff_exponentPolynomial_top`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.coeff_exponentPolynomial_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all rational polynomials H,Q and natural r, the coefficient of degree r in exponentPolynomial(H,Q,r) equals H.coeff(0) times Q.coeff(0)^r divided by r!. No nonvanishing assumption is imposed.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.coeff_exponentPolynomial_top`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.eval_exponentPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.exponentPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients.natDegree_exponentPolynomial_le`
