# Uniform resolvent and exact padding size

## Abstract

Uniform CTLN cascade resolvent bounds and exact integer padding.

For Liu’s core, write $I_{k}$ for the core index type, $N_{k}$ for the non-edge matrix, $w_{k}$ for the vector of natural-number class weights, and $\left(B_{k}\right)\left(t\right) = t \cdot I - T_{k}$ for the shift of the effective matrix. The dot product with the weight vector uses ordinary matrix transpose. `D5/L/LinearAlgebra/liu2026unbounded`

Let $S_{k} = \sum_{i \in I_{k}} \left(w_{k}\right)_{i}$ be the total core weight. Set $L_{k} = 16 \cdot k^{2} \cdot U_{k - 1}$ and $K_{0,k} = 10 \cdot 32^{k} \cdot \left(L_{k}\right)^{14}$. These are natural numbers, cast to the reals in the resolvent inequality.

**Lemma 1.1 (Binary entries of the non-edge matrix).**

$$\forall k: \mathbb{N}, \forall i, j: I_{k}, \left(N_{k}\right)_{i,j} \in \{0, 1\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds.nonedge_zero_or_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Each row of the non-edge matrix is a single indicator or a sum of indicators at two distinct columns. This bounds the sum of the entry norms in each row of the effective matrix by the total weight plus one, using the single hub-column correction.

**Theorem 1.2 (Uniform bound for the weighted resolvent scalar).**

$$\begin{aligned}\forall k: \mathbb{N}, 3 \leq k &\longrightarrow \forall K: \mathbb{R}, K_{0,k} \leq K \longrightarrow\\&\forall t: \mathbb{C}, \Re t \leq -\frac{1}{k} \longrightarrow \operatorname{det}\left(\left(B_{k}\right)\left(t\right)\right) \ne 0 \land \left\lVert t \cdot \left(w_{k}\right)^{\mathrm{T}} \cdot \left(B_{k}\right)\left(t\right)^{-1} \cdot \mathbf{1} \right\rVert < K\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds.cascade_uniform_resolvent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The positive denominator bound and the characteristic polynomial identity give invertibility throughout the half-plane. Inverting the shift against the all-ones vector supplies the unit-forced solution. `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.cascadeP_denominator_bound` · `D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_charpoly`

For $\left\lVert t \right\rVert \leq L_{k}$, use the coordinate estimate. At larger radii, use $2 \cdot (S_{k} + 1) \leq L_{k}$ in the row equation at a coordinate of maximal modulus to bound every scaled coordinate by two. Summing with the class weights bounds the scalar by $9 \cdot 32^{k} \cdot \left(L_{k}\right)^{14}$, which is strictly below the minimum padding weight. Dividing the scalar by the padding weight gives a correction of modulus below one in the rank-one determinant formula for the padded compression. `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.cascade_resolvent_coordinate_bound`

**Theorem 1.3 (A sufficient size for an exact integer padding weight).**

$$\begin{aligned}\forall k, n: \mathbb{N}, 3 \leq k \land 2^{640 \cdot k} \leq n &\longrightarrow \exists K: \mathbb{N}, \\&K = n - S_{k} \land K_{0,k} \leq K \land S_{k} + K = n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds.exact_padding_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The Chebyshev bound on the logarithm of the least common multiple from one through k − 1 bounds the top weight by $2^{40 \cdot k}$. Consequently $L_{k} \leq 2^{44 \cdot k}$ and $S_{k} + K_{0,k} \leq 2^{640 \cdot k}$. For every size in the statement, natural-number subtraction now yields a clone weight meeting the minimum and attaining that size exactly.

This supplies the size budget for the exact-size construction at ratio k − 1, which answers the logarithmic lower-bound question in Section 5 of Liu’s arXiv:2612.00072v2. `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.exists_logarithmic_witnesses`

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascade.cascade_charpoly`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds.cascade_uniform_resolvent`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds.exact_padding_size`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds.nonedge_zero_or_one`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.cascadeP_denominator_bound`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds.cascade_resolvent_coordinate_bound`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.exists_logarithmic_witnesses`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascade](CtlnCascade.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascadeCoordinateBounds](CtlnCascadeCoordinateBounds.md)
