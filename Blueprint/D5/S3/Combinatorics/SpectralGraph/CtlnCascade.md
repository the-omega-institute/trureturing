# The weighted CTLN cascade

## Abstract

Characteristic polynomial and forced coordinate of the weighted CTLN cascade.

The weighted core uses the non-edge matrix of Liu's combinatorial threshold-linear network in Section 3, with scale ratio $R = 1024$ and amplifier $M = R^{k - 2}$. Its index type $I_{k}$ is the disjoint union of the hub, the five base vertices, and one triple per level from two through $k - 1$. The base order is 2, 1, 5, 3, 4 and each triple is ordered P, B, A.

$T_{k} = N \cdot D_{w} - \mathbf{1} \cdot \left(e_{0}\right)^{T}$ is the effective matrix. Here N is the core non-edge matrix, the diagonal holds the column weights, and the hub weight is one.

The scale $U_{\ell} = M \cdot W_{0} \cdot R^{\ell - 1}$ uses the paper's bottom weight $W_{0}$, which is the scale ratio times the least common multiple from one through $k - 1$.

$$
\begin{aligned}A_{j} = \prod_{k - j \leq \ell \leq k - 1} U_{\ell}\\E_{k} = X^{2 \cdot k} + \sum_{1 \leq j \leq k - 1} (\frac{k}{k - j} \cdot A_{j} \cdot X^{2 \cdot k - 2 \cdot j}) + k \cdot M \cdot A_{k - 1}\\P_{k} = E_{k} + \frac{1}{2 \cdot k} \cdot E_{k}'\end{aligned}
$$

**Theorem 1.1 (Characteristic polynomial).**

$$\forall k: \mathbb{N}, 3 \leq k \longrightarrow \operatorname{charpoly}\left(T_{k}\right) = X^{k} \cdot P_{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_charpoly` (`✓ std3`). ∎

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

This is the polynomial identity of Proposition 3.1, equation (5), for the indicated weights. The polynomial variable is over the complex numbers. The non-hub block of the shifted matrix is lower triangular with diagonal t. Normalizing the hub coordinate to one and eliminating the other rows gives the scalar Schur complement at nonzero t, $\frac{\left(P_{k}\right)\left(t\right)}{t^{2 \cdot k - 1}}$. The determinant identity at nonzero t extends to a polynomial identity by agreement on infinitely many points.

**Theorem 1.2 (Forced coordinate at vertex 1).**

$$\forall k: \mathbb{N}, 3 \leq k \longrightarrow \forall t: \mathbb{C}, t \ne 0 \longrightarrow \forall x: I_{k} \to \mathbb{C}, (t \cdot I - T_{k}) \cdot x = \mathbf{1} \longrightarrow \frac{\left(P_{k}\right)\left(t\right)}{t^{2 \cdot k - 2}} \cdot x\left(1\right) = t + (1 + \frac{1}{t}) \cdot \sum_{1 \leq \ell \leq k - 1} (\prod_{\ell < j \leq k - 1} \frac{U_{j}}{t^{2}})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_resolvent_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Read the non-hub rows with constant forcing one, subtract the same affine offset at every level, and unroll the resulting recurrence. The hub row fixes the top endpoint. The characteristic polynomial identifies the coefficient of the vertex-1 coordinate. An empty suffix product is one. The equation holds for every solution under the stated hypotheses.

The quantitative padding argument uses this equation with the inverse of the shifted matrix applied to the all-ones vector in the region where that inverse exists. The numerator and polynomial lower bound contain the same product of level scales. Its cancellation bounds the vertex-1 coordinate before substitution through the other rows.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_charpoly`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_resolvent_coordinate`
