# The primitive norm criterion for literal integer execution

## Abstract

Exact primitive norm criteria for integral execution of rational norm-preserving transitions.

**Theorem 1.1 (A reduced scale has denominator one exactly when the primitive norm divides the invariant norm).**

Lean statement: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.norm_divides_iff_reduced_denominator_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.norm_divides_iff_reduced_denominator_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero M and coprime b,a with N b² = M a², divisibility of N by M is equivalent to b=1.

**Theorem 1.2 (Literal integer scale criterion for a primitive quaternion direction).**

Lean statement: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.literal_scale_iff_primitive_norm_divides`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.literal_scale_iff_primitive_norm_divides` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given an explicit signed Bézout vector v with r·v=1, a reduced scale a/b of the nonzero integer quaternion r has an integer realization exactly when the primitive squared norm of r divides the invariant squared norm N.

**Theorem 1.3 (The exact square of a reduced rational denominator).**

Lean statement: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.reduced_denominator_square_gcd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.reduced_denominator_square_gcd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive reduced denominator b, nonzero primitive squared norm M, and N b²=M a², the denominator square multiplied by gcd(M,N) equals M. This expresses the exact denominator without quotient division or prime factorization.

**Theorem 1.4 (The exact Euclidean quotient equals the denominator square).**

Lean statement: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.reduced_denominator_square_quotient`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.reduced_denominator_square_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same nonzero norm and reduced positive denominator assumptions, the Euclidean quotient of M by gcd(M,N) is exactly b².

**Theorem 1.5 (Arbitrary starting scales are classified by denominator divisibility).**

Lean statement: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.clears_reduced_scale_iff_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.clears_reduced_scale_iff_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a normalized primitive quaternion with an explicit Bezout vector, the reduced scale with numerator a and denominator b clears after multiplying by s exactly when b divides s.

**Theorem 1.6 (Positive binary least common multiple and its square).**

Lean statement: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.exists_lcm_and_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.exists_lcm_and_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Euclidean gcd factorization constructs a positive lcm of two denominators, whose square has the lcm universal property for their squares.

**Theorem 1.7 (Exact common clearing scale of an entire finite prefix list).**

Lean statement: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.all_prefix_lcm_and_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.all_prefix_lcm_and_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive finite denominator list, including the empty list, there exists a positive least clearing scale L and all common clearing scales are exactly multiples of L. The squared list has exactly the multiples of L².

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.all_prefix_lcm_and_square`
- Truth anchor: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.clears_reduced_scale_iff_dvd`
- Truth anchor: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.exists_lcm_and_square`
- Truth anchor: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.literal_scale_iff_primitive_norm_divides`
- Truth anchor: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.norm_divides_iff_reduced_denominator_one`
- Truth anchor: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.reduced_denominator_square_gcd`
- Truth anchor: `D5/S3/Quantum/AURICOmega/PrimitiveNormGuard.reduced_denominator_square_quotient`
