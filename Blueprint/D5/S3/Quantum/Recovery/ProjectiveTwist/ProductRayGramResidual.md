# The oriented residual of four product rays

## Abstract

The oriented residual of four product rays

**Theorem 1.1 (The product Gram determinant is the squared wedge residual).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual.physical_product_gram_determinant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual.physical_product_gram_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual four product spinors have a Gram matrix given by the entrywise product of the two spinor Grams. Its determinant is the squared modulus of the alternating product of four wedges, including when some wedges vanish. The identity uses the four tensor-product rows and no abstract Gram-rank or projectivity assumption.

**Theorem 1.2 (The residual is the oriented cross-ratio mismatch).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual.physical_product_cross_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual.physical_product_cross_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the two anchor-wedge products are nonzero, the same determinant is the squared cross-ratio mismatch weighted by the squared anchor products. An RT application uses the conjugated companion Gram in the actual supported branch, not just its chord moduli. The result does not close the reciprocal pencil, the phase and positivity constraints, or the full RT problem.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual.physical_product_cross_ratio`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual.physical_product_gram_determinant`
