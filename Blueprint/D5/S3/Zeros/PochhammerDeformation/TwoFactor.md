# Two-factor Pochhammer Root Preservation

## Abstract

Two-factor Pochhammer Root Preservation

**Theorem 1.1 (Vishnyakova Open Problem 1.9).**

Lean statement: `D5/S3/Zeros/PochhammerDeformation/TwoFactor.lOp_mul_preserves_unit_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/PochhammerDeformation/TwoFactor.lOp_mul_preserves_unit_interval` (`✓ std3`). ∎

*Resolves.* `Problems/vishnyakova-2026-open-problem-1-9` (proved) by `D5/S3/Zeros/PochhammerDeformation/TwoFactor.lOp_mul_preserves_unit_interval`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vishnyakova-2026-open-problem-1-9","declaration_gid":"D5/S3/Zeros/PochhammerDeformation/TwoFactor.lOp_mul_preserves_unit_interval","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

For every a>0 and nonzero real polynomials f and g with transformed zeros in [-1,0], the transform of f*g is nonzero and all its complex roots lie in the same interval. At any point outside the interval a common square-root scale puts the reciprocal differences from all roots of both factors in the open right half-plane. The weighted derivative product identity, negative kernel roots and polarization exclude a zero there. Both endpoints and nonzero constants are included. This is Open Problem 1.9 of arXiv:2608.03723v1 with the operator of Definition 1.4.

## References

- Truth anchor: `D5/S3/Zeros/PochhammerDeformation/TwoFactor.lOp_mul_preserves_unit_interval`
- Dependency: [D5/S3/Zeros/PochhammerDeformation/HalfPlanePolarization](HalfPlanePolarization.md)
- Dependency: [D5/S3/Zeros/PochhammerDeformation/NegativeKernel](NegativeKernel.md)
- Dependency: [D5/S3/Zeros/PochhammerDeformation/ProductIdentity](ProductIdentity.md)
