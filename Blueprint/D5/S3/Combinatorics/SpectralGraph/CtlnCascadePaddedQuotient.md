# The padded CTLN cascade quotient

## Abstract

Positive stability and strictly positive solutions for the padded CTLN cascade quotient.

Put the clone first and the cascade core second. Write N for the core non-edge matrix, w for the column of core weights, and $p$ for the padded weight column with clone weight K and core weights w. The hub is vertex 0 and its weight is one.

**Definition 1.1 (Zero-column clone).**

$$N_{+} = blocks\left(0, \left(e_{0}\right)^{T}, 0, N\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.paddedNonedge` (`✓ std3`).

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The four block arguments are in row order. The clone column vanishes. The only missing input to the clone is from the hub, so the clone row on core columns is $\left(e_{0}\right)^{T}$. This is Liu's construction in Lemma 2.3, with the clone placed first.

**Definition 1.2 (Padded matrix).**

$$Q\left(\varepsilon, \delta\right) = \varepsilon \cdot I + \left(1 - \varepsilon\right) \cdot \mathbf{1} \cdot p^{T} + \left(\delta + \varepsilon\right) \cdot N_{+} \cdot D_{p}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.paddedQuotient` (`✓ std3`).

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The matrix has complex entries, with real parameters and weights embedded into the complex numbers. The clone column of $N_{+} \cdot D_{p}$ is zero, the clone row on the core remains $\left(e_{0}\right)^{T}$, and the core block is $N \cdot D_{w}$.

**Theorem 1.3 (Identification with the clique quotient).**

$$Q\left(\varepsilon, \delta\right) = \operatorname{quotientMatrix}\left(p, N_{+}, \varepsilon, \delta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.paddedQuotient_eq_quotientMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

For natural k and K and arbitrary real epsilon and delta, use the natural class-size vector p in the clique quotient. The weighted column formulas agree after casting. Positive class sizes are required for the blow-up stability and positivity equivalences.

For natural $k \geq 3$, fix $q = k - 1, \delta = \frac{\left(k - 1\right) \cdot \varepsilon}{1 - \varepsilon}$. For epsilon in the open unit interval this is the legal CTLN curve at exact ratio q. Along it, the matrix decomposes as

$$
\begin{aligned}Q\left(\varepsilon, \frac{\left(k - 1\right) \cdot \varepsilon}{1 - \varepsilon}\right) = \left(1 - \varepsilon\right) \cdot \mathbf{1} \cdot p^{T} + \varepsilon \cdot B_{\varepsilon}\\B_{\varepsilon} = I + c\left(\varepsilon\right) \cdot N_{+} \cdot D_{p}\\c\left(\varepsilon\right) = 1 + \frac{q}{1 - \varepsilon},\quad c\left(0\right) = k\end{aligned}
$$

For the real clone weight K, define the padding threshold by $\left(K_{0}\right)\left(k\right) = 10 \cdot 32^{k} \cdot \left(16 \cdot k^{2} \cdot U_{k - 1}\right)^{14}$. Here $U_{k - 1}$ is the top cascade weight at scale ratio 1024.

**Theorem 1.4 (Positive stability for sufficiently large padding).**

$$k \geq 3 \land K \geq \left(K_{0}\right)\left(k\right) \longrightarrow \exists r, 0 < r \leq 1 \land \forall \varepsilon, 0 < \varepsilon < r \longrightarrow \operatorname{PositiveStable}\left(Q\left(\varepsilon, \frac{\left(k - 1\right) \cdot \varepsilon}{1 - \varepsilon}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.positiveStable_paddedQuotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Positive stability means that the determinant of the shifted quotient is nonzero at every complex z with nonpositive real part.

The padding bound makes K positive. Use the weighted mean and the core entries minus that mean as coordinates. A mean m and core difference vector u reconstruct the clone entry as $m - \frac{w^{T} \cdot u}{K}$ and the core as $m \cdot \mathbf{1} + u$. The leading term acts by the total weight on the mean coordinate and by zero on the difference coordinates. The lower-right block of the limiting perturbation in these coordinates is

$$
\begin{aligned}C_{K} = I + k \cdot \left(G_{K}\right)^{-1} \cdot T\\G_{K} = I + \frac{\mathbf{1} \cdot w^{T}}{K},\quad T = N \cdot D_{w} - \mathbf{1} \cdot \left(e_{0}\right)^{T}\end{aligned}
$$

Set $t = \frac{z - 1}{k}$. The padding metric is invertible because K is positive and the core weights are nonnegative. Multiplying the shifted compression by the metric on the left gives

$$
G_{K} \cdot \left(z \cdot I - C_{K}\right) = k \cdot \left(t \cdot I - T + \frac{t}{K} \cdot \mathbf{1} \cdot w^{T}\right)
$$

If $\Re z \leq 0$, then $\Re t \leq -\frac{1}{k}$. On this domain the cascade resolvent estimate gives an invertible core shift and $\left\lVert s\left(t\right) \right\rVert < K$, where $s\left(t\right) = t \cdot w^{T} \cdot \left(t \cdot I - T\right)^{-1} \cdot \mathbf{1}$. The bound keeps the rank-one determinant factor $1 + \frac{s\left(t\right)}{K}$ nonzero. Positive stability of the compression and the positive total weight yield the small positive interval for the quotient.

**Theorem 1.5 (Positive solutions for nonnegative padding).**

$$k \geq 3 \land K \geq 0 \longrightarrow \exists r, 0 < r \leq 1 \land \forall \varepsilon, 0 < \varepsilon < r \longrightarrow \exists x > 0, Q\left(\varepsilon, \frac{\left(k - 1\right) \cdot \varepsilon}{1 - \varepsilon}\right) \cdot x = \mathbf{1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.exists_positive_paddedQuotient_solution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The vector x is real and strictly positive in every coordinate. The matrix acts on its complex embedding.

At epsilon zero, the perturbation has diagonal blocks 1 and $I + k \cdot N \cdot D_{w}$. Its lower-left block vanishes and its upper-right block is $k \cdot \left(e_{0}\right)^{T}$. The core block has integer entries and its determinant is one modulo k, hence nonzero. The positive core solution extends to the clone with entry $1 - k \cdot v_{0}$, which equals the core vertex-2 entry by that vertex's row equation.

Continuity of the inverse preserves positivity of $b_{\varepsilon} = \left(B_{\varepsilon}\right)^{-1} \cdot \mathbf{1}$ near zero. The quotient solution is $x = \frac{b_{\varepsilon}}{\varepsilon + \left(1 - \varepsilon\right) \cdot p^{T} \cdot b_{\varepsilon}}$. The denominator is positive on the stated interval because epsilon is positive and all weights are nonnegative.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.exists_positive_paddedQuotient_solution`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.paddedNonedge`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.paddedQuotient`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.paddedQuotient_eq_quotientMatrix`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.positiveStable_paddedQuotient`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascade](CtlnCascade.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds](CtlnCascadeBounds.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascadePositiveCore](CtlnCascadePositiveCore.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup](CtlnCliqueBlowup.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/RankOnePadding](../../LinearAlgebra/Matrix/RankOnePadding.md)
