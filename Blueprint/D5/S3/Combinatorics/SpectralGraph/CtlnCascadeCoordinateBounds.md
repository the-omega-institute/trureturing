# Denominator and coordinate bounds for the cascade

## Abstract

Bounds for the CTLN cascade denominator and the coordinates of a unit-forced solution.

For Liu’s weighted core, let $\left(B_{k}\right)\left(t\right) = t \cdot I - T_{k}$ be the shift of the effective matrix on the core index type $I_{k}$. The polynomial $P_{k}$ is $E_{k} + \frac{1}{2 \cdot k} \cdot E_{k}'$ over the complex numbers, as in Proposition 3.1, equation (5). `D5/L/LinearAlgebra/liu2026unbounded`

Use the coefficient ratios of the even polynomial from the frequency theorem. Set $L_{k} = 16 \cdot k^{2} \cdot U_{k - 1}$ and $X_{k} = 32^{k} \cdot \left(L_{k}\right)^{4}$. `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors.cascadeE_frequency_bounds`

**Theorem 1.1 (A denominator bound on the shifted half-plane).**

$$\begin{aligned}\forall k: \mathbb{N}, 3 \leq k &\longrightarrow \exists \omega: \operatorname{Fin}\left(k\right) \to \mathbb{R}, \\&(\forall i: \operatorname{Fin}\left(k\right), \frac{3}{4} \cdot s_{i} < \left(\omega_{i}\right)^{2} < \frac{5}{4} \cdot s_{i}) \land\\&E_{k} = \prod_{i \in \operatorname{Fin}\left(k\right)}(X^{2} + \left(\omega_{i}\right)^{2}) \land\\&(\forall t: \mathbb{C}, \Re t \leq -\frac{1}{k} \longrightarrow \frac{\prod_{i \in \operatorname{Fin}\left(k\right)} \max\left(\left\lVert t \right\rVert^{2}, \left(\omega_{i}\right)^{2}\right)}{4^{k + 1} \cdot k^{2} \cdot L_{k}} \leq \left\lVert \left(P_{k}\right)\left(t\right) \right\rVert)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.cascadeP_denominator_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The paired imaginary factors give a product lower bound for the modulus of the even polynomial with denominator $4^{k} \cdot k^{2} \cdot L_{k}$. The log-derivative estimate bounds the modulus of the derivative correction factor from below by one quarter. Multiplying the two bounds gives the stated estimate for $P_{k}$. The same frequencies work for every shift in the half-plane.

**Theorem 1.2 (A bound for every unit-forced coordinate).**

$$\begin{aligned}\forall k: \mathbb{N}, 3 \leq k &\longrightarrow \forall t: \mathbb{C}, \forall x: I_{k} \to \mathbb{C}, \\&\Re t \leq -\frac{1}{k} \land \left\lVert t \right\rVert \leq L_{k} \land \left(B_{k}\right)\left(t\right) \cdot x = \mathbf{1} \longrightarrow\\&\forall i: I_{k}, \left\lVert x_{i} \right\rVert \leq 9 \cdot \left(L_{k}\right)^{8} \cdot X_{k}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.cascade_resolvent_coordinate_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Use the lower frequency brackets to bound the normalized suffix products in the vertex-1 equation. The normalized product cancels against the product in the denominator bound after the powers of the shift are accounted for. This bounds the modulus of the vertex-1 coordinate by $X_{k}$. `D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_resolvent_coordinate`

The shifted level sums satisfy a recurrence with nondecreasing multiplier moduli. Propagate from the base while the moduli are at most one and from the hub end where they exceed one. The resulting unshifted level sums have modulus at most $5 \cdot \left(L_{k}\right)^{6} \cdot X_{k}$. Substitution into the unit-forced rows then gives the bound at every core vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_resolvent_coordinate`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.cascadeP_denominator_bound`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.cascade_resolvent_coordinate_bound`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors.cascadeE_frequency_bounds`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascade](CtlnCascade.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors](CtlnCascadeFactors.md)
- Dependency: [D5/S3/Zeros/SeparatedComplexProduct](../../Zeros/SeparatedComplexProduct.md)
