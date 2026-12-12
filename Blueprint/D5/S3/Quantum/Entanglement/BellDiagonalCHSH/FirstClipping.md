# First CHSH clipping in the Bell tetrahedron

## Abstract

First contact and clipped volume for the Bell-diagonal CHSH score.

Let T be the whole physical Bell-diagonal tetrahedron with volume 8/3. For a real threshold b, let C_b be the solid where all three sums of two squared correlations are at most b². For nonnegative b this is the sublevel of half the optimized spin CHSH score. Write G(b) for one minus the normalized strict volume tail and D(b) for the volume of C_b outside T divided by the volume of T. All volumes use three-dimensional Lebesgue measure. [Source statement and proof](https://github.com/the-omega-institute/trureturing/issues/43726#issuecomment-7654079055)

**Theorem 1.1 (Sharp containment threshold).**

$$0\le b\implies (C_{b}\subseteq T\iff b\le \frac{\sqrt{2}}{3})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.cylinderSolid_subset_tetrahedron_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each signed pair sum is at most 2b/√2. Adding the three bounds for each face gives containment up to contact. The point with all three coordinates equal to b/√2 witnesses failure above contact.

**Theorem 1.2 (Cumulative law and exterior loss).**

$$0\le b\implies G(b)=3(2-\sqrt{2})b^{3}-D(b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.volumeCDF_eq_uncut_sub_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The solid consists of a cube of half-side b/√2 and six disjoint protrusions. The protrusion with x > b/√2 has a transverse square of area 4(b²−x²). Integration gives uncut volume 8(2−√2)b³. Measurable complementation identifies G with the fraction of T inside the solid.

**Theorem 1.3 (Cumulative law through first contact).**

$$0\le b\le \frac{\sqrt{2}}{3}\implies G(b)=3(2-\sqrt{2})b^{3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.volumeCDF_through_contact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Containment makes the exterior loss vanish throughout this closed interval.

**Theorem 1.4 (Exact exterior loss through unit radius).**

$$\frac{\sqrt{2}}{3}\le b\le 1\implies D(b)=9\int_{\frac{1}{3}}^{c} (x-\frac{1-x}{2})^{2}\,dx+9\int_{c}^{u} (s_{b}(x)-\frac{1-x}{2})^{2}\,dx$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.clippingLoss_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here c = b/√2, s_b(x) = √(b²−x²), and u = (1+2√(5b²−1))/5. Adding two distinct face inequalities shows that simultaneous strict violations require a coordinate of magnitude greater than 1. The four exterior caps are therefore pairwise disjoint on this interval.

The part of a cap inside the cube has volume (3c−1)³/6. Each cap meets three positive protrusions after orienting its face normal to (1,1,1). For c < x ≤ u the transverse square is cut by y+z > 1−x, leaving a triangle of area 2(s_b(x)−(1−x)/2)². The first normalized integral equals (3c−1)³/4.

**Theorem 1.5 (Cubic right-hand loss).**

$$b\to (\frac{\sqrt{2}}{3})^{+}\implies D(b)/\delta^{3}\to 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.clippingLoss_cubic_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write δ = 3b/√2−1. Near contact the square-root section is bounded by affine sections with support lengths δ−16δ² and δ. Their normalized integrals bound the protrusion contribution between 3(δ−16δ²)³/4 and 3δ³/4. The cube contribution is δ³/4.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.clippingLoss_cubic_limit`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.clippingLoss_exact`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.cylinderSolid_subset_tetrahedron_iff`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.volumeCDF_eq_uncut_sub_loss`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping.volumeCDF_through_contact`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail](TetrahedronTail.md)
