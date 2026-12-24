# Coordinate derivatives of polynomial evaluation

## Abstract

Coordinate derivatives of polynomial evaluation

**Theorem 1.1 (Analytic derivative along a single coordinate).**

Lean statement: `D5/S3/Analytic/Polynomial/CoordinateDerivative.has_deriv_at_eval_update`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/CoordinateDerivative.has_deriv_at_eval_update` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a multivariate polynomial over a nontrivially normed field with decidable equality on the index type, vary one coordinate of the evaluation point. At every parameter value the analytic derivative is evaluation of the formal partial derivative at the updated point. Substituting a univariate indeterminate for the chosen coordinate and constants for the other coordinates gives a polynomial whose derivative equals the same substitution applied to the formal partial.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/CoordinateDerivative.has_deriv_at_eval_update`
