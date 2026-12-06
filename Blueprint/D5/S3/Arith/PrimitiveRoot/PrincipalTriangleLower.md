# An unconditional principal triangular sum

## Abstract

An unconditional principal triangular sum

**Definition 1.1 (The strict triangular Mangoldt sum).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.smoothedMangoldt`

*Formalization.* `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.smoothedMangoldt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural range ends at ceil(x)-1, exactly the natural numbers n<x. Lambda is the actual von Mangoldt function and Lambda(0)=Lambda(1)=0. At integer endpoints the entering term has weight zero. For x<=0 the range is empty.

**Theorem 1.2 (The full principal Mangoldt sum).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.principal_smoothedCharacterSum_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.principal_smoothedCharacterSum_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a prime modulus p, the real principal character sum equals smoothedMangoldt(p). Every nonzero n<p is a unit modulo p and the principal character is one there; Lambda(0)=0 removes the zero term. This identity needs no zero hypothesis and retains prime powers. PrincipalTriangleLower uses it for its unconditional Chebyshev lower bound.

**Theorem 1.3 (A linear principal term without RH).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.principal_smoothedCharacterSum_large`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.principal_smoothedCharacterSum_large` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prime p≥5000000, the real part of the triangular sum for the principal character is at least (23/50)p. The sum retains all von Mangoldt prime powers. A prime power that is a primitive root supplies its prime base as a primitive root in the sieve.

ChebyshevThirty.psi_nat_lower supplies ψ(n)≥cn−5(1+log n), where c=log(2)/2+log(3)/3+log(5)/5−log(30)/30 and c≥921/1000. Exact discrete summation gives S(p)=p⁻¹Σ(k<p)ψ(k), hence S(p)≥c(p−1)/2−5(1+log p). The tangent bound for log at five million implies log p≤p/50000 throughout this range, yielding the stated bound. The prime-modulus principal sum is identified with S(p) using Triangular.Principal.principal_smoothedCharacterSum_eq. No zeta zero hypothesis is used in this proof. The explicit loss relative to p/2 is epsilon=1/25; the smaller primes are handled by separate kernel certificates.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.principal_smoothedCharacterSum_eq`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.principal_smoothedCharacterSum_large`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.smoothedMangoldt`
- Dependency: [D5/S3/Arith/PrimitiveRoot/CharacterSieve](CharacterSieve.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/ChebyshevThirty](ChebyshevThirty.md)
