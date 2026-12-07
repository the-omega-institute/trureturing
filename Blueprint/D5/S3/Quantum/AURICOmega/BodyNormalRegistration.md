# Rational homogeneous body normal and meridian registration

## Abstract

Exact homogeneous Gauss normal and meridian registration for rational arc-body rays.

**Theorem 1.1 (The homogeneous normal squared-norm defect).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_norm_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_norm_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q=(a,b) with imaginary vector b and registered imaginary length s, the normal numerator is (s(s−a),(a+s)b). Its squared norm minus 2s²(q·q) is ((a+s)²−2s²)(b·b−s²).

**Theorem 1.2 (The homogeneous meridian squared-norm defect).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_meridian_norm_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_meridian_norm_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The meridian numerator is (s(a+s),(a−s)b). Its squared norm minus 2s²(q·q) is ((a−s)²−2s²)(b·b−s²).

**Theorem 1.3 (The exact normal-meridian overlap defect).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_meridian_dot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_meridian_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dot of the two numerators equals (a+s)(a−s)(b·b−s²).

**Theorem 1.4 (True transverse registration gives equal-length orthogonal normal and meridian).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_registered_normal_meridian`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_registered_normal_meridian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When b·b=s² both raw vectors have squared norm 2s²(q·q) and their dot vanishes. For positive s,a, after unit normalization these give the actual regular body normal and meridian tangent.

**Theorem 1.5 (The normal numerator respects homogeneous scaling).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Simultaneously scaling q and its registered transverse magnitude s by k multiplies the raw normal by k².

**Theorem 1.6 (The existing Omega heap implements the Gauss-normal reflection).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_reflection`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_reflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On b·b=s², let q' be the existing triad [Im(q),q,1]. The normal numerator with reflected length as equals as times the negative conjugate of the original normal numerator. Under positive a,s, this is the actual ambient reflected normal.

**Theorem 1.7 (The actual Gauss normal is an Omega heap operation).**

Lean statement: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_heap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_heap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the registered transverse magnitude satisfies b·b=s², the raw normal numerator is exactly the existing triad [−s+b,q,1]. On a fixed positive meridian the induced normalized Gauss registration therefore is a fixed half-turn offset of quaternion conjugation.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_meridian_norm_defect`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_heap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_meridian_dot`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_norm_defect`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_reflection`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_normal_scale`
- Truth anchor: `D5/S3/Quantum/AURICOmega/BodyNormalRegistration.body_registered_normal_meridian`
