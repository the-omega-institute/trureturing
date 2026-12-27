# Invertible elements up to scalars are the elements of norm one

## Abstract

In a quadratic algebra over a field with nonzero discriminant the quotient of an element by its conjugate identifies the invertible elements up to nonzero scalars with the elements of norm one, with an explicit inverse.

The elements of the algebra are z = x + yt with t² = bt + c. The conjugate conj(z) is x + by − yt, the norm N(z) is x² + bxy − cy² and the discriminant is b² + 4c.

The coefficients lie in a field, which is given by its operations and a relation that plays the part of equality. Nothing is said about the inverse of zero.

The Cayley map sends z to cay(z) = z²/N(z), which is z/conj(z) for every invertible z.

The word decidable means that every element of the field is zero or not zero. For the rational numbers this is a theorem of OmegaMath.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Invertible elements and elements of norm one).**

$${(\forall z, \left(\operatorname{invertible}\left(z\right) \Leftrightarrow \operatorname{N}\left(z\right) \ne 0\right) \land \left(\operatorname{N}\left(z\right) = 1 \Leftrightarrow z \cdot \operatorname{conj}\left(z\right) = 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/CayleyQuotient.units_and_norm_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The discriminant may be zero here.

The clauses are Omega.QuadPoly.isUnit_iff_norm_ne_zero and norm_eq_one_iff_mul_conj.

**Theorem 1.2 (The Cayley map on classes of invertible elements).**

$$b^{2} + 4 \cdot c \ne 0 \Rightarrow \left(\left(\left(\left(\left({(\forall z, \operatorname{invertible}\left(z\right) \Rightarrow \left(\operatorname{N}\left(\operatorname{cay}\left(z\right)\right) = 1 \land \operatorname{cay}\left(z\right) \cdot \operatorname{conj}\left(z\right) = z\right))} \land {(\forall z, w, \left(\operatorname{invertible}\left(z\right) \land \operatorname{invertible}\left(w\right)\right) \Rightarrow \left(\operatorname{cay}\left(z \cdot w\right) = \operatorname{cay}\left(z\right) \cdot \operatorname{cay}\left(w\right) \land \left(\operatorname{cay}\left(z\right) = \operatorname{cay}\left(w\right) \Leftrightarrow {(\exists s, s \ne 0 \land z = s \cdot w)}\right)\right))}\right) \land \left(decidable \Rightarrow {(\forall w, \operatorname{N}\left(w\right) = 1 \Rightarrow {(\exists z, \operatorname{invertible}\left(z\right) \land \operatorname{cay}\left(z\right) = w)})}\right)\right) \land {(\forall w, \left(\operatorname{N}\left(w\right) = 1 \land w \ne -1\right) \Rightarrow \left(\operatorname{invertible}\left(1 + w\right) \land \operatorname{cay}\left(1 + w\right) = w\right))}\right) \land \operatorname{invertible}\left(2 \cdot t - b\right)\right) \land \operatorname{cay}\left(2 \cdot t - b\right) = -1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/CayleyQuotient.cayley_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Together the clauses say that the map induces an isomorphism from the invertible elements up to nonzero scalars onto the elements of norm one, with explicit preimages. The scalar s lies in the field.

Only the clause that every element of norm one is a value assumes decidability.

This is Omega.QuadPoly.cayley_quotient_equiv.

## References

- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/CayleyQuotient.cayley_quotient`
- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/CayleyQuotient.units_and_norm_one`
