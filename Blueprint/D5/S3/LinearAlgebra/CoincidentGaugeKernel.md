# The rank defect at a shared gauge root

## Abstract

Compute the kernel when two auxiliary gauge roots coincide off the physical spectrum.

**Theorem 1.1 (Residual rank measures the missing polarizations).**

Lean statement: `D5/S3/LinearAlgebra/CoincidentGaugeKernel.kernel_rank_defect`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/CoincidentGaugeKernel.kernel_rank_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a shared auxiliary root, use complementary coordinates for the gauge directions. The ungauged physical block P is an isomorphism and the gauge-fixed symbol maps a physical and gauge pair (x, g) to (P x + A C x, 0). The residual map D on the gauge space is the identity plus C composed with the inverse of P and with A.

Over a division ring, with the gauge space finite dimensional, the nullity of the gauge-fixed symbol plus the rank of D is twice the dimension of the gauge space. The physical modules themselves need no finite-dimensional hypothesis.

The kernel consists of the free gauge component and the compatible gauge-condition amplitude c = C x. Given c in the kernel of D, the unique corresponding physical component is the negative of the inverse of P applied to A c. This identifies the symbol kernel with the product of the residual kernel and the gauge space. Rank–nullity applied to D gives the stated count.

## References

- Truth anchor: `D5/S3/LinearAlgebra/CoincidentGaugeKernel.kernel_rank_defect`
