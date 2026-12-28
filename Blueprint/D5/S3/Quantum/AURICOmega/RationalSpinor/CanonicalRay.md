# Canonical representatives of rational rays

## Abstract

Every rational ray of integer quaternions contains exactly one primitive quaternion whose first nonzero coordinate is positive, and with these representatives the laws of the ternary product hold as equalities of coordinates.

Two nonzero integer quaternions a and b lie on one rational ray, written Ray(a, b), when k a = l b for some nonzero integers k and l. An integer quaternion is canonical when its four coordinates have greatest common divisor one and its first nonzero coordinate is positive.

The quaternion can(q) is q divided by the greatest common divisor of its coordinates, with the sign chosen so that the first nonzero coordinate is positive. The reduced ternary product [a, b, c] is can(a conj(b) c). The equalities below are equalities of all four integer coordinates.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Each ray has exactly one canonical representative).**

$$\forall q \in IntegerQuaternions,\; q \ne 0 \Rightarrow \left(\exists n \in CanonicalQuaternions,\; \operatorname{Ray}\left(n, q\right) \land \left(\forall m \in CanonicalQuaternions,\; \operatorname{Ray}\left(m, q\right) \Rightarrow m = n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay.canonical_representative_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Ternion.existsUnique_canonical.

**Theorem 1.2 (Equality of rays is equality of coordinates).**

$$\forall a \in IntegerQuaternions, b \in IntegerQuaternions,\; \left(a \ne 0 \land b \ne 0\right) \Rightarrow \left(\operatorname{Ray}\left(a, b\right) \Leftrightarrow \operatorname{can}\left(a\right) = \operatorname{can}\left(b\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay.ray_iff_canonical_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Ternion.rayEquiv_iff_canonical_eq.

**Theorem 1.3 (The arguments may be reduced first).**

$$\forall a \in IntegerQuaternions, b \in IntegerQuaternions, c \in IntegerQuaternions,\; \left(\left(a \ne 0 \land b \ne 0\right) \land c \ne 0\right) \Rightarrow {[\operatorname{can}\left(a\right), \operatorname{can}\left(b\right), \operatorname{can}\left(c\right)]} = {[a, b, c]}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay.canonical_triad_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Ternion.canonicalTriad_canonical.

**Theorem 1.4 (The laws of the ternary product hold for the representatives).**

$$\forall x \in CanonicalQuaternions, y \in CanonicalQuaternions, z \in CanonicalQuaternions, u \in CanonicalQuaternions, v \in CanonicalQuaternions,\; \left(\left(\operatorname{Canonical}\left({[x, y, z]}\right) \land {[x, x, y]} = y\right) \land {[x, y, y]} = x\right) \land {[{[x, y, z]}, u, v]} = {[x, y, {[z, u, v]}]}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay.canonical_triad_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No equivalence of rays occurs in these equations, because both sides are canonical.

The clauses are Omega.Ternion.canonicalTriad_isCanonical, canonicalTriad_left_absorption, canonicalTriad_right_absorption and canonicalTriad_assoc.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay.canonical_representative_unique`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay.canonical_triad_laws`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay.canonical_triad_reduction`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay.ray_iff_canonical_eq`
