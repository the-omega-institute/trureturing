# Affine residue criterion for the unramified counts

## Abstract

With a primitive cube root of unity in the odd residue field, cubic evaluation is bijective exactly when its residue is affine with nonzero slope.

**Theorem 1.1 (The affine residue criterion).**

Lean statement: `D5/S3/Algebra/FiniteRings/Telveenus/Unramified.eval_bijective_iff_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/Telveenus/Unramified.eval_bijective_iff_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let π be a surjective local ring homomorphism from a finite commutative ring to a field of characteristic different from two with a primitive cube root of unity. The evaluation of Ax³ + Bx² + Cx + D is bijective exactly when π(A) = π(B) = 0 and π(C) ≠ 0, for every choice of D.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/Telveenus/Unramified.eval_bijective_iff_affine`
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/LocalCubic](LocalCubic.md)
- Dependency: [D5/S3/Algebra/FiniteRings/Telveenus/Quadratic](Quadratic.md)
