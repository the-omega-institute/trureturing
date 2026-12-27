# The chain rule for divided-power derivatives

## Abstract

The coefficients of divided-power derivatives over any commutative semiring, and the chain rule of every order for the composite of two polynomials without division by factorials.

The coefficients lie in a commutative semiring, so nothing is subtracted or divided. The semiring is given by its operations and a relation that plays the part of equality and up to which the laws hold. The natural numbers are an example.

For a polynomial p, coeff(p, i) is the coefficient of degree i and D(k, p) the divided-power derivative of order k. The composite comp(p, q) is p(q(X)). The characteristic is arbitrary, and no factorial is divided out.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The coefficients of a divided-power derivative).**

$$\left({(\forall k, p, i, \operatorname{coeff}\left(\operatorname{D}\left(k, p\right), i\right) = \operatorname{binomial}\left(i + k, k\right) \cdot \operatorname{coeff}\left(p, i + k\right))} \land {(\forall p, \operatorname{D}\left(0, p\right) = p)}\right) \land {(\forall k, p, q, p = q \Rightarrow \operatorname{D}\left(k, p\right) = \operatorname{D}\left(k, q\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule.derivative_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two lists of coefficients give the same polynomial when they agree in every degree. The last clause says that the derivative depends only on the polynomial.

The clauses are Omega.CoeffList.coeff_hasse, hasse_zero and hasse_congr.

**Theorem 1.2 (The chain rule of every order).**

$${(\forall p, q, k, \operatorname{D}\left(k, \operatorname{comp}\left(p, q\right)\right) = {\sum_{j\le k} \operatorname{comp}\left(\operatorname{D}\left(j, p\right), q\right) \cdot \operatorname{coeff}\left(\operatorname{increment}\left(q, k\right)^{j}, k\right)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule.chain_rule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here increment(q, k) is the polynomial D(1, q)T + D(2, q)T² + … + D(k, q)Tᵏ in a new variable T, and the last factor is the coefficient of Tᵏ in its power of order j.

This is Omega.CoeffList.hasse_comp_eq_sum.

**Theorem 1.3 (The orders one, two and three).**

$${(\forall p, q, \left(\operatorname{D}\left(1, \operatorname{comp}\left(p, q\right)\right) = \operatorname{comp}\left(\operatorname{D}\left(1, p\right), q\right) \cdot \operatorname{D}\left(1, q\right) \land \operatorname{D}\left(2, \operatorname{comp}\left(p, q\right)\right) = \operatorname{comp}\left(\operatorname{D}\left(1, p\right), q\right) \cdot \operatorname{D}\left(2, q\right) + \operatorname{comp}\left(\operatorname{D}\left(2, p\right), q\right) \cdot \operatorname{D}\left(1, q\right)^{2}\right) \land \operatorname{D}\left(3, \operatorname{comp}\left(p, q\right)\right) = \operatorname{comp}\left(\operatorname{D}\left(1, p\right), q\right) \cdot \operatorname{D}\left(3, q\right) + 2 \cdot \operatorname{comp}\left(\operatorname{D}\left(2, p\right), q\right) \cdot \operatorname{D}\left(1, q\right) \cdot \operatorname{D}\left(2, q\right) + \operatorname{comp}\left(\operatorname{D}\left(3, p\right), q\right) \cdot \operatorname{D}\left(1, q\right)^{3})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule.chain_rule_low_orders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factor two in order three counts the two sums 1 + 2 and 2 + 1.

The clauses are Omega.CoeffList.hasse_comp_one, hasse_comp_two and hasse_comp_three.

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule.chain_rule`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule.chain_rule_low_orders`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule.derivative_coefficients`
