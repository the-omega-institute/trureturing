# Rational bilateral transport of normal and tangent data

## Abstract

Exact bilateral rotor numerators for the registered normal connection.

**Theorem 1.1 (The two bilateral factors have identical exact squared norm).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_factor_norms`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_factor_norms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For integer normal numerators n,p, put s=n·n. The factors A=s+p conjugate(n), B=s+conjugate(n)p both have squared norm D=s(s+2 n·p+p·p). The normalized map is defined when D is nonzero.

**Theorem 1.2 (The bilateral numerator multiplies every dot product by D squared).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_dot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The raw map is q ↦ A q B. Its dot product identity follows from the pinned left and right Hamilton quaternion similarity identities and the exact common factor norm.

**Theorem 1.3 (The exact normal registration defect for unequal squared norms).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_normal_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_normal_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The raw normal image A n B equals D p plus (n·n)((n·n)−(p·p))(n+p). The formula is valid for arbitrary integer normal numerators.

**Theorem 1.4 (Equal-length normal numerators register exactly).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_normal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_normal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If n·n=p·p then A n B=D p, giving exact endpoint registration after dividing by the nonzero real denominator.

**Theorem 1.5 (Equal-length normal registration transports the tangent hyperplane).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_tangent_dot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_tangent_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under equal squared norms and D≠0, the exact dot of p with the raw image A q B is D(n·q). Thus every registered tangent vector with n·q=0 maps to a vector orthogonal to p.

**Theorem 1.6 (Ambient past–future reflection intertwines the bilateral numerator).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_reflection`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_reflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ambient linear reflection is q ↦ −conjugate(q). Simultaneously reflecting both registered normals exchanges and conjugates the rotor factors, so the reflected input has exactly the reflected output.

**Theorem 1.7 (Reflection preserves the same exact denominator).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_reflection_denominator`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_reflection_denominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The common squared norm D is invariant under simultaneous ambient reflection of the normal numerators, giving the same normalization for both reflected paths.

**Theorem 1.8 (Orthogonal projected normals give the exact endpoint overlap product).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.normal_right_join_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRotor.normal_right_join_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For s=b·b nonzero, the homogeneous tangent projections of a,c at b are orthogonal exactly when s(a·c)=(a·b)(b·c). For equal-norm normal numerators and acute dot products this is the exact additive normal log-overlap clock.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.normal_right_join_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_dot`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_factor_norms`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_normal`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_normal_defect`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_reflection`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_reflection_denominator`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRotor.rotor_tangent_dot`
