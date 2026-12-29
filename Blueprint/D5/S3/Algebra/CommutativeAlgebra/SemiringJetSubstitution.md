# Substituting a jet into a polynomial over a commutative semiring

## Abstract

Jets of every order over any commutative semiring, and the coefficients obtained by substituting a jet into a polynomial, expressed by divided-power derivatives.

The coefficients lie in a commutative semiring, so nothing is subtracted or divided. The semiring is given by its operations and a relation that plays the part of equality and up to which the laws hold. The natural numbers are an example.

A jet of order n is an expression a₀ + a₁η + … + aₙηⁿ with η to the power n + 1 equal to zero, and coeff(a, k) is its coefficient of degree k. For a polynomial p the divided-power derivative D(k, p) sends c Xᵐ to binomial(m, k) c X to the power m − k, term by term.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The jets form a commutative semiring).**

$$\left(\operatorname{CommutativeSemiring}\left(\operatorname{Jets}\left(n\right)\right) \land {(\forall c, d, \operatorname{const}\left(c + d\right) = \operatorname{const}\left(c\right) + \operatorname{const}\left(d\right) \land \operatorname{const}\left(c \cdot d\right) = \operatorname{const}\left(c\right) \cdot \operatorname{const}\left(d\right))}\right) \land {(\forall a, b, k, \operatorname{coeff}\left(a \cdot b, k\right) = {\sum_{i\le k} \operatorname{coeff}\left(a, i\right) \cdot \operatorname{coeff}\left(b, k - i\right)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.jet_semiring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here const(c) is the constant c read as a jet. The embedding also sends zero to zero and one to one.

The clauses are Omega.SemiringJet.jetsLaws, const_isHom and mul_apply_eq_sum.

**Theorem 1.2 (Substituting the increment).**

$${(\forall n, k, p, k \le n \Rightarrow \left(\operatorname{coeff}\left(\operatorname{p}\left(eta\right), k\right) = \operatorname{coeff}\left(p, k\right) \land {(\forall x, \operatorname{coeff}\left(\operatorname{p}\left(x + eta\right), k\right) = \operatorname{eval}\left(\operatorname{D}\left(k, p\right), x\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.increment_substitution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The values p(η) and p(x + η) are computed in the jets of order n, and eval(q, x) is the value of the polynomial q at x.

The clauses are Omega.SemiringJet.aeval_increment and aeval_add_increment.

**Theorem 1.3 (Substituting an arbitrary jet).**

$${(\forall n, d, {(\forall p, r, k, k \le n \Rightarrow \operatorname{coeff}\left(\operatorname{p}\left(r + d\right), k\right) = {\sum_{j\le k} \operatorname{eval}\left(\operatorname{D}\left(j, p\right), r\right) \cdot \operatorname{coeff}\left(d^{j}, k\right)})} \Leftrightarrow \operatorname{coeff}\left(d, 0\right) = 0)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.jet_substitution_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the left d is one fixed jet, and p and r run through all polynomials and all coefficients. So the condition on the constant coefficient of d cannot be dropped.

This is Omega.SemiringJet.aeval_jet_iff.

**Theorem 1.4 (The case of order two).**

$${(\forall p, r, d, d_{0} = 0 \Rightarrow \left(\left(\operatorname{coeff}\left(\operatorname{p}\left(r + d\right), 0\right) = \operatorname{eval}\left(p, r\right) \land \operatorname{coeff}\left(\operatorname{p}\left(r + d\right), 1\right) = \operatorname{eval}\left(\operatorname{D}\left(1, p\right), r\right) \cdot d_{1}\right) \land \operatorname{coeff}\left(\operatorname{p}\left(r + d\right), 2\right) = \operatorname{eval}\left(\operatorname{D}\left(1, p\right), r\right) \cdot d_{2} + \operatorname{eval}\left(\operatorname{D}\left(2, p\right), r\right) \cdot \left(d_{1}\right)^{2}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.order_two_substitution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The value p(r + d) is computed in the jets of order two.

This is Omega.SemiringJet.aeval_jet_order_two.

**Theorem 1.5 (The jets of order two over a commutative ring).**

$$\left(\left(\left({(\forall a, b, a = b \Leftrightarrow \operatorname{truncate}\left(a\right) = \operatorname{truncate}\left(b\right))} \land {(\forall c, {(\exists a, \operatorname{truncate}\left(a\right) = c)})}\right) \land {(\forall c, \operatorname{truncate}\left(\operatorname{const}\left(c\right)\right) = \operatorname{const}\left(c\right))}\right) \land \operatorname{truncate}\left(eta\right) = eta\right) \land {(\forall a, b, \operatorname{truncate}\left(a + b\right) = \operatorname{truncate}\left(a\right) + \operatorname{truncate}\left(b\right) \land \operatorname{truncate}\left(a \cdot b\right) = \operatorname{truncate}\left(a\right) \cdot \operatorname{truncate}\left(b\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.order_two_jets_are_second_order_jets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here the coefficients lie in a commutative ring, and truncate keeps the coefficients of the degrees zero, one and two. Its values are the second-order jets a₀ + a₁η + a₂η² of the module on second-order jet rings.

The clauses are Omega.SemiringJet.truncate_equivalent_iff, exists_truncate_eq, truncate_const, truncate_eta, truncate_add and truncate_mul.

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.increment_substitution`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.jet_semiring`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.jet_substitution_iff`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.order_two_jets_are_second_order_jets`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution.order_two_substitution`
