# Second-order jets over a commutative ring

## Abstract

Second-order jets over any commutative ring form a commutative ring in which a jet is invertible exactly when its constant coefficient is, with explicit formulas for inverses and quotients.

A second-order jet over a commutative ring is an expression a = a₀ + a₁η + a₂η² with three coefficients in the ring and η³ = 0. Sums are taken coefficient by coefficient. The product is the product of polynomials in η, cut off from η³ on. Two jets are equal when their three coefficients are equal. A scalar c is also read as the jet c + 0η + 0η².

A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value. The coefficient ring need not be a field or an ordered ring, and it may have zero divisors.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The jets form a commutative ring).**

$$\left(\left(\operatorname{CommutativeRing}\left(Jets\right) \land eta^{3} = 0\right) \land \left(\forall a \in Jets,\; a = a_{0} + a_{1} \cdot eta + a_{2} \cdot eta^{2}\right)\right) \land \left(\forall c \in Scalars, d \in Scalars,\; \operatorname{jet}\left(c\right) = \operatorname{jet}\left(d\right) \Leftrightarrow c = d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.jet_ring_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause says that the jets satisfy all laws of a commutative ring. In the last clause jet(c) is the scalar c read as a jet, so different scalars remain different jets.

The clauses are Omega.RingJet2.ringLaws, eta_cube, eq_const_add_eta and const_equivalent_iff. The theorem does not mention the quotient of the polynomial ring by the cube of the variable.

**Theorem 1.2 (A jet is invertible exactly when its constant coefficient is).**

$$\forall b \in Jets,\; \left(\left(\left(\exists c \in Jets,\; b \cdot c = 1\right) \Leftrightarrow \left(\exists u \in Scalars,\; b_{0} \cdot u = 1\right)\right) \land \left(\forall c \in Jets,\; b \cdot c = 1 \Leftrightarrow \left(b_{0} \cdot c_{0} = 1 \land c = c_{0} - \left(c_{0}\right)^{2} \cdot b_{1} \cdot eta + {(\left(c_{0}\right)^{3} \cdot \left(b_{1}\right)^{2} - \left(c_{0}\right)^{2} \cdot b_{2})} \cdot eta^{2}\right)\right)\right) \land \left(\forall c \in Jets, d \in Jets,\; \left(b \cdot c = 1 \land b \cdot d = 1\right) \Rightarrow c = d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.jet_inverse_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause speaks about the existence of an inverse in the jets and in the coefficient ring. The second clause determines every inverse from its constant coefficient, and the third clause says that there is at most one inverse.

The clauses are Omega.RingJet2.exists_inverse_iff, mul_equivalent_one_iff and inverse_unique.

**Theorem 1.3 (The coefficients of a quotient).**

$$\forall a \in Jets, b \in Jets, f \in Jets,\; \forall u \in Scalars,\; b_{0} \cdot u = 1 \Rightarrow \left(b \cdot f = a \Leftrightarrow \left(\left(f_{0} = u \cdot a_{0} \land f_{1} = u \cdot {(a_{1} - f_{0} \cdot b_{1})}\right) \land f_{2} = u \cdot {(a_{2} - f_{1} \cdot b_{1} - f_{0} \cdot b_{2})}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.jet_quotient_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar u is an inverse of the constant coefficient of b. The equations determine the three coefficients of the quotient one after another.

This is Omega.RingJet2.mul_equivalent_iff.

**Theorem 1.4 (Equal quotients).**

$$\forall a \in Jets, b \in Jets, c \in Jets, d \in Jets,\; \left(\operatorname{Invertible}\left(b_{0}\right) \land \operatorname{Invertible}\left(d_{0}\right)\right) \Rightarrow \left(\frac{a}{b} = \frac{c}{d} \Leftrightarrow a \cdot d = c \cdot b\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.jet_quotient_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quotient a/b is the jet with the coefficients of the preceding theorem, computed with a given inverse of the constant coefficient of b. Since numerator and denominator enter only through the cross products, extending a fraction does not change the quotient.

This is Omega.RingJet2.quotient_equivalent_iff.

**Theorem 1.5 (Invertible jets with integer coefficients).**

$$\forall b \in IntegerJets,\; \left(\exists c \in IntegerJets,\; b \cdot c = 1\right) \Leftrightarrow \left(b_{0} = 1 \lor b_{0} = -1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.integer_jet_inverse_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The jet 2 + η has a constant coefficient different from zero and no inverse with integer coefficients.

This is Omega.RingJet2.exists_inverse_int_iff.

**Theorem 1.6 (Invertible jets with rational coefficients).**

$$\forall b \in RationalJets, c \in RationalJets,\; b \cdot c = 1 \Leftrightarrow \left(b_{0} \ne 0 \land c = \frac{1}{b_{0}} - \frac{b_{1}}{\left(b_{0}\right)^{2}} \cdot eta + {(\frac{\left(b_{1}\right)^{2}}{\left(b_{0}\right)^{3}} - \frac{b_{2}}{\left(b_{0}\right)^{2}})} \cdot eta^{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.rational_jet_inverse_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The formula is the one of the criterion for general rings, with the reciprocal of the constant coefficient in place of c₀.

This is Omega.RingJet2.mul_equivalent_one_ratio_iff.

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.integer_jet_inverse_iff`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.jet_inverse_criterion`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.jet_quotient_eq_iff`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.jet_quotient_iff`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.jet_ring_laws`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing.rational_jet_inverse_iff`
