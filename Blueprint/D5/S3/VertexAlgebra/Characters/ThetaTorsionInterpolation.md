# Finite two-torsion interpolation

## Abstract

Finite two-torsion interpolation for the genus-two theta quadrics.

Let V = F₂² with its coordinate dot product. For four coordinates x indexed by V over a field K, the shift T₍ₑ,ᵈ₎x at s is (−1)^(s·d) x(s+e). The quadric Q₍ₐ,ᵦ₎(x) is the sum over s in V of (−1)^(s·b) x(s)x(s+a). The phase of c = (a,b) at t = (e,d) is χc(t) = (−1)^(a·d+b·e). All exponents are binary.

**Theorem 1.1 (Ten even characteristics).**

Lean statement: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.even_card`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.even_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are ten pairs c = (a,b) in V × V with a·b = 0.

**Theorem 1.2 (Odd quadrics vanish).**

Lean statement: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.quad_odd_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.quad_odd_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In characteristic zero, Q₍ₐ,ᵦ₎(x) = 0 for every x when a·b = 1. Reindexing by s ↦ s+a swaps the two coordinates and negates the sum.

**Theorem 1.3 (Covariance under signed shifts).**

Lean statement: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.quad_translate`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.quad_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over any field K, Qc(Tt x) = χc(t) Qc(x) for every x, c and t. The two d-signs in the product contribute (−1)^(a·d), and reindexing by s ↦ s+e contributes (−1)^(b·e).

For the sampling statements, take K of characteristic zero and a coefficient function w on the even characteristics. The sixteen samples S(t) are the sums of w(r) Qr(Tt x) over the even r. In a theta application these samples correspond to torsion values after normalization by the square of the common translation scalar. That identification and the quadratic expansion on the Kummer variety are analytic inputs to the application.

**Theorem 1.4 (Unnormalized diagonal equation).**

Lean statement: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.sample_sum`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.sample_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each even c, the sum over t of χc(t) S(t) equals 16 w(c) Qc(x). The products χc χr sum to sixteen for r = c and to zero otherwise.

**Theorem 1.5 (Weighted coefficient recovery).**

Lean statement: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.sample_average`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.sample_average` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each even c, the sum of χc(t) S(t) divided by sixteen equals w(c) Qc(x), including when Qc(x) = 0.

**Theorem 1.6 (Coefficient recovery at a nonzero quadric).**

Lean statement: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.recover_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.recover_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each even c with Qc(x) ≠ 0, dividing that average by Qc(x) recovers w(c).

**Theorem 1.7 (Criterion for unique reconstruction).**

Lean statement: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.samples_injective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.samples_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed x, the map from the ten coefficients to the sixteen samples is injective exactly when every even Qc(x) is nonzero. A zero quadric makes a coefficient supported at its characteristic invisible in all samples.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.even_card`
- Truth anchor: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.quad_odd_zero`
- Truth anchor: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.quad_translate`
- Truth anchor: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.recover_coefficient`
- Truth anchor: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.sample_average`
- Truth anchor: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.sample_sum`
- Truth anchor: `D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation.samples_injective_iff`
