# The CHSH law on the separable Bell octahedron

## Abstract

The CHSH score distribution on the separable Bell octahedron.

Write O for the Bell-diagonal correlations with |x|+|y|+|z| ≤ 1. Draw correlations uniformly in product Lebesgue volume, and let X be the square root of the largest pair-square sum, or half the optimized spin CHSH score. Let G(b) be the probability of X ≤ b. For b ≥ 0 the sublevel is the part of the pairwise cylinder solid C_b in O. [Source derivation](https://github.com/the-omega-institute/trureturing/issues/43762#issuecomment-7657383943)

**Theorem 1.1 (Volume normalization).**

$$Vol(O)=\frac{4}{3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.volume_octahedron` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At fixed x in [−1,1] the transverse diamond has area 2(1−|x|)². The two halves each integrate to 2/3, and the central section has zero three-dimensional volume.

**Theorem 1.2 (Outside thresholds).**

$$(b\le0\implies G(b)=0) \land (1\le b\implies G(b)=1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.octahedronCDF_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square root is nonnegative, and its zero sublevel is a singleton of zero volume. Each pair norm is bounded by the sum of the three magnitudes, so the whole octahedron is included at unit radius.

**Theorem 1.3 (Adjacent cap intersection).**

$$0\le b\le1\implies (b\le\frac{1}{\sqrt{2}}\implies B(b)=0)\land (\frac{1}{\sqrt{2}}<b\implies B(b)=4\int_{\frac{1}{\sqrt{2}}}^{b}(\sqrt{2}u-1)\sqrt{b^{2}-u^{2}}\,du)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.adjacentVolume_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write β = 1/√2. On [0,1], B(b) is the ordinary volume in C_b where x+y > 1+|z|. With u=(x+y)/√2 and v=(x−y)/√2 the section is a rectangle for β < u ≤ b. Its side lengths are 2√(b²−u²) and 2(√2u−1). The bound b ≤ 1 makes each coordinate at most 1 in magnitude. The two strict face inequalities then imply |z| < min(x,y), so the xy-cylinder bound suffices for the other two. Thus B is zero through β and equals four times the displayed section integral above β. At β the integral has equal endpoints.

**Theorem 1.4 (Exact cumulative law).**

$$0\le b\le1\implies G(b)=6(2-\sqrt{2})b^{3}-4D_{T}(b)+9B(b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.octahedronCDF_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The physical tetrahedron T and its central reflection −T intersect in O. For b in [0,1], the strict caps within each parity are disjoint, so a point lies in at most two caps. An opposite pair is disjoint. Each of the four caps of T meets three adjacent caps of −T, and coordinate permutations and signed flips give each pair the volume B(b).

The cylinder volume is 8(2−√2)b³. Each tetrahedral exterior has volume (8/3)D_T(b), where D_T is clippingLoss. Inclusion–exclusion adds back 12B(b). Dividing by 4/3 yields the multipliers 6, −4 and 9.

The frozen tetrahedral balance and contact theorem give D_T(b)=0 through √2/3. The frozen clippingLoss_exact gives D_T on [√2/3,1]. Together with the adjacent overlap and outside thresholds, these formulas give G on the whole real line. [First tetrahedral clipping](FirstClipping.md)

**Theorem 1.5 (Sharp left-hand cubic tail).**

$$b\to1^{-}\implies \frac{1-G(b)}{(1-b)^{3}}\to3$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.octahedronCDF_cubic_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1/2 ≤ s ≤ 1 the six signed axial caps above magnitude s are disjoint. Integrating the transverse diamonds gives their total probability 3(1−s)³. Near b=1, an axial magnitude above b implies X>b. Conversely, X>b forces a magnitude above b−4(1−b)². Putting ε=1−b, the normalized tail quotient lies between 3 and 3(1+4ε)³. Both bounds tend to 3 from the left of unit radius.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.adjacentVolume_exact`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.octahedronCDF_balance`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.octahedronCDF_cubic_limit`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.octahedronCDF_outside`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron.volume_octahedron`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/FirstClipping](FirstClipping.md)
