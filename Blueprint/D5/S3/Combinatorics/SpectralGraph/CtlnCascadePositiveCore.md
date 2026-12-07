# Strict positivity on the cascade core

## Abstract

A strictly positive real solve for the weighted CTLN cascade at the fixed coefficient k.

Use the core of Section 3 with a hub at vertex 0, five base vertices, and one triple per level from 2 through $k - 1$. The source-column weights form the diagonal $D_{w}$ and N is the core non-edge matrix. The choice of scales is $R = 1024, M = R^{k - 2}$. The bottom weight is R times the least common multiple of the integers from 1 through $k - 1$, and $U_{\ell} = M \cdot W_{0} \cdot R^{\ell - 1}$ uses the amplified bottom scale at level 1.

**Theorem 1.1 (Positive forced core solve).**

$$\exists v > 0, \left(I + k \cdot N \cdot D_{w}\right) \cdot v = \mathbf{1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePositiveCore.exists_positive_core_solution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

For every natural $k \geq 3$, the solution has strictly positive real entries and the matrix equation uses their componentwise embedding into the complex numbers. This specializes the row elimination of Proposition 3.2 to $c = k, q = k - 1$ with the fixed amplifier above.

Write $x = v_{1}$. The base rows give the hub and vertex-2 coordinates $v_{0} = \frac{k - 1 + x}{k^{2}}, v_{2} = \frac{1 - x}{k}, v_{2} = 1 - k \cdot v_{0}$. Every tower P coordinate equals x. With $\alpha_{\ell} = \frac{k - \ell}{\ell}$, use the hub equation to obtain the top A coordinate and the B rows to descend through the tower. Writing the A and B coordinates as a and b gives

$$
\begin{aligned}a_{k - 1} = \frac{k^{2} - k + 1 - x}{k^{3} \cdot U_{k - 1}} - \alpha_{k - 1} \cdot x\\a_{\ell} = \frac{k - 1 + a_{\ell + 1}}{k^{2} \cdot U_{\ell}} - \alpha_{\ell} \cdot x,\quad 2 \leq \ell < k - 1\\b_{\ell} = \frac{1 - a_{\ell}}{k}\\a_{2} = k^{5} \cdot W_{0} \cdot M^{2} \cdot x - \left(k - 1\right)\end{aligned}
$$

The last equality is the bottom B row after substituting the two base coordinates feeding it. The backward equations express $a_{\ell} = d_{\ell} - e_{\ell} \cdot x$. Matching the two expressions for the level-2 A coordinate fixes $x = \frac{k - 1 + d_{2}}{k^{5} \cdot W_{0} \cdot M^{2} + e_{2}}$. At k equal to three the top is level 2 and the descent has no intermediate step.

The bounds give $0 < x < \frac{1}{k^{4} \cdot W_{0} \cdot M^{2}}$ and $\left(1 + k^{2} \cdot M\right) \cdot x < 1$, which makes the base coordinates strictly positive. For every tower level the backward solution satisfies $0 < a_{\ell} < 1$, so both A and B coordinates are strictly positive.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePositiveCore.exists_positive_core_solution`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascade](CtlnCascade.md)
