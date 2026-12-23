# Linear independence of reciprocal powers

## Abstract

A linearly independent family of rational functions over any field.

**Definition 1.1 (The rational function at each index).**

Lean statement: `D5/S3/Arith/FunctionField/ReciprocalPowerIndependence.reciprocalPowerTerm`

*Formalization.* `D5/S3/Arith/FunctionField/ReciprocalPowerIndependence.reciprocalPowerTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over a field K, the term at index zero is 1 in K(X). At each positive index n, the term is the reciprocal of Xⁿ − 1.

**Theorem 1.2 (Every vanishing finite relation has zero coefficients).**

Lean statement: `D5/S3/Arith/FunctionField/ReciprocalPowerIndependence.linear_independent_reciprocal_powers`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FunctionField/ReciprocalPowerIndependence.linear_independent_reciprocal_powers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every field K, every finite set of natural-number indices, and every choice of coefficients in K, a vanishing linear combination of the corresponding terms has zero coefficients at all indices in the set.

The multiplicative valuation at infinity of the term at index n is exp(−n), including n = 0. For positive n, the valuation of Xⁿ strictly exceeds that of 1, so subtracting 1 preserves it. Nonzero coefficients have valuation 1. If any coefficient is nonzero, the summand at the least such index has strictly greatest valuation. The sum inherits this nonzero valuation.

## References

- Truth anchor: `D5/S3/Arith/FunctionField/ReciprocalPowerIndependence.linear_independent_reciprocal_powers`
- Truth anchor: `D5/S3/Arith/FunctionField/ReciprocalPowerIndependence.reciprocalPowerTerm`
