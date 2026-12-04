# Signed composition of octant Hurwitz gates

## Abstract

Native signed Hurwitz gate compositions carry two independent ternary turns.

Each gate is a pair of scalar-positive Hurwitz half-units. The three imaginary signs of each factor are listed positive before negative, with the last sign varying fastest. The left factor is the outer index. A pair acts by multiplying the input on the left by the left rotor and on the right by the conjugate of the right rotor.

**Definition 1.1 (Finite test for a signed composition).**

Lean statement: `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel`

*Formalization.* `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply the second factor by the first separately on each side. Accept if both products equal the target factors or both equal their negatives.

**Definition 1.2 (Finite test for composition modulo output sign).**

Lean statement: `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.projectiveRel`

*Formalization.* `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.projectiveRel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Allow an independent sign on each target factor. Exactly one negative sign negates the output for every input. The word with first gate 0 and second gate 3 matches gate 58 after forgetting output sign.

**Theorem 1.3 (The signed test agrees with the action on all rational quaternions).**

Lean statement: `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel_iff_action`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel_iff_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation reverses products, so chronological composition puts the same second-times-first order on both rotor factors. The rational coefficients embed into the reals and the rational coordinate basis spans the real quaternion space. This gives the hypotheses of QuaternionModelAutomorphism.mul_mul_eq_mul_mul_iff on real unit inputs. Injectivity of the coefficient embedding returns the common-sign criterion for the rational factors.

For example, two applications of gate 0 act as gate 63 on every input. Each target has three positive and one negative two-factor lift on each side. The common-sign rule therefore gives ten ordered words per target and 640 records. The independent-sign rule gives sixteen words per target. The gate family and exact arithmetic appear in https://github.com/the-omega-institute/trureturing-requests/issues/1418.

**Theorem 1.4 (The two axial turns add separately on signed matches).**

Lean statement: `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.turns_add`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.turns_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation permutes the ordered unoriented axes i, j, k. The forward cycle has turn one and the reverse cycle has turn two in the integers modulo three. Four rotors realize each cycle. Each factor can be chosen independently, so the gate labels realize all four pairs of nonzero turns.

A sign on the rotor disappears under conjugation. For a native match the second and first turns therefore add to the target turn on both sides. For scalar-positive rotors, equal turns also give equal right cosets of the conjugated rotors modulo the eight coordinate units. The axis and coset conventions appear in https://github.com/the-omega-institute/trureturing-requests/issues/1417.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.projectiveRel`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel_iff_action`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HurwitzGateRelation.turns_add`
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzChiralParity](HurwitzChiralParity.md)
- Dependency: [D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction](NativeCyclicSpinObstruction.md)
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionModelAutomorphism](QuaternionModelAutomorphism.md)
