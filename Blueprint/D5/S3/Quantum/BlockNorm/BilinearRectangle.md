# Complex bilinear rectangle

## Abstract

Simultaneous sign averaging controls the two opposite-corner inner products of a complex bilinear contraction.

**Theorem 1.1 (Balance and optimize the two input radii).**

Lean statement: `D5/S3/Quantum/BlockNorm/BilinearRectangle.bilinear_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/BlockNorm/BilinearRectangle.bilinear_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict a contractive complex bilinear map to two orthonormal input pairs. Each corner deficit is one minus its squared norm. Averaging the two simultaneous signs gives two inner-product terms whose phases align independently. At unit radii this gives the balanced bound. Optimizing over the product and ratio of positive radii bounds the sum of the two moduli by the sum of the corresponding geometric means of deficits. A positive approximation includes zero deficits.

## References

- Truth anchor: `D5/S3/Quantum/BlockNorm/BilinearRectangle.bilinear_cap`
