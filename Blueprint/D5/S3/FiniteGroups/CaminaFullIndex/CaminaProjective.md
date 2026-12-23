# Projective quotients and scalar twists

## Abstract

Scalar quotients and the induced action of field automorphisms.

**Definition 1.1 (Automorphisms of the projective quotient).**

$$\forall(\operatorname{I}\operatorname{R}:\operatorname{Type})[\operatorname{Fintype}\operatorname{I}][\operatorname{DecidableEq}\operatorname{I}][\operatorname{CommRing}\operatorname{R}](\operatorname{e}:\operatorname{RingAut}(\operatorname{R}))(\operatorname{x}:\operatorname{PGL}(\operatorname{I},\operatorname{R})),\operatorname{pglAut}(\operatorname{e})(\operatorname{x})=\operatorname{map}(\operatorname{toRingHom}(\operatorname{e}),\operatorname{x})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pglAut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the ring automorphism e to matrix entries and pass to projective classes. Scalar units map to scalar units, and the inverse is obtained from the inverse ring automorphism.

**Theorem 1.2 (Action on a projective matrix class).**

$$\forall(\operatorname{I}\operatorname{R}:\operatorname{Type})[\operatorname{Fintype}\operatorname{I}][\operatorname{DecidableEq}\operatorname{I}][\operatorname{CommRing}\operatorname{R}](\operatorname{e}:\operatorname{RingAut}(\operatorname{R}))(\operatorname{g}:\operatorname{GL}(\operatorname{I},\operatorname{R})),\operatorname{pglAut}(\operatorname{e})(\operatorname{mk}(\operatorname{g}))=\operatorname{mk}(\operatorname{map}(\operatorname{toRingHom}(\operatorname{e}),\operatorname{g}))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pglAut_mk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying the induced automorphism to the projective class of a matrix is the projective class of its entrywise image.

**Definition 1.3 (Action of ring automorphisms).**

$$\forall(\operatorname{I}\operatorname{R}:\operatorname{Type})[\operatorname{Fintype}\operatorname{I}][\operatorname{DecidableEq}\operatorname{I}][\operatorname{CommRing}\operatorname{R}](\operatorname{e}:\operatorname{RingAut}(\operatorname{R})),\operatorname{pglAction}(\operatorname{I},\operatorname{R})(\operatorname{e})=\operatorname{pglAut}(\operatorname{e})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pglAction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The monoid homomorphism sends each ring automorphism to pglAut of that automorphism.

**Theorem 1.4 (Projective conjugacy).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pgl_isConj_mk_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pgl_isConj_mk_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two projective classes are conjugate exactly when their linear representatives satisfy the conjugacy relation up to a scalar unit.

**Theorem 1.5 (Cardinality of a projective image).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.card_scalar_mul_card_pgl_image`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.card_scalar_mul_card_pgl_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite subgroup of the general linear group containing the scalar units, its order is the product of the scalar unit order and the order of its projective image.

**Theorem 1.6 (Prime order in a scalar quotient).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.orderOf_pgl_mk_eq_prime`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.orderOf_pgl_mk_eq_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonscalar linear element whose p-th power is scalar has projective order p when p is prime.

**Theorem 1.7 (Trace determines the scalar twist).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.scalar_twist_eq_one_of_trace_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.scalar_twist_eq_one_of_trace_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a domain, if the matrix being conjugated has nonzero trace, the scalar in its projective self-conjugacy equation must be one.

**Theorem 1.8 (Projective centralizer without scalar twists).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.card_scalar_mul_card_pgl_centralizer`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.card_scalar_mul_card_pgl_centralizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every projective self-conjugacy scalar twist is trivial, the linear centralizer order equals the product of the scalar unit order and the projective centralizer order.

## References

- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.card_scalar_mul_card_pgl_centralizer`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.card_scalar_mul_card_pgl_image`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.orderOf_pgl_mk_eq_prime`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pglAction`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pglAut`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pglAut_mk`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.pgl_isConj_mk_iff`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective.scalar_twist_eq_one_of_trace_ne_zero`
