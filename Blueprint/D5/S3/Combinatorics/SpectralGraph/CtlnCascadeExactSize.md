# A logarithmic lower bound for non-clique CTLN stability

## Abstract

Exact-size CTLN witnesses at the cascade ratio with a logarithmic lower bound.

For a loopless directed graph on n vertices, the non-edge matrix N has zero diagonal and a one at row i and column j exactly when the arc from j to i is missing. Let I be the identity and J the all-ones matrix. The CTLN matrix is $A\left(N, \varepsilon, \delta\right) = \varepsilon \cdot I + \left(1 - \varepsilon\right) \cdot J + \left(\delta + \varepsilon\right) \cdot N$.

**Definition 1.1 (Exact-size non-clique networks).**

$$\begin{aligned}\forall n: \mathbb{N}, \forall q: \mathbb{R}, &\operatorname{HasWitness}\left(n, q\right) \iff 1 < q \land\\&\exists N: \mathbb{R}^{n \times n}, (\forall i, j: [n], N_{ij} \in \{0, 1\}) \land\\&(\forall i: [n], N_{ii} = 0) \land (\exists i, j: [n], i \ne j \land N_{ij} = 1) \land\\&\exists \varepsilon, \delta: \mathbb{R}, 0 < \varepsilon < 1 \land 0 < \delta \land \varepsilon < \frac{\delta}{1 + \delta} \land \frac{\delta \cdot \left(1 - \varepsilon\right)}{\varepsilon} = q \land\\&(\exists x: \mathbb{R}^{n}, (\forall i: [n], 0 < x_{i}) \land A\left(N, \varepsilon, \delta\right) \cdot x = \mathbf{1}) \land\\&\operatorname{PositiveStable}\left(A\left(N, \varepsilon, \delta\right)\right) \land \operatorname{Nondegenerate}\left(A\left(N, \varepsilon, \delta\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.HasWitness` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The missing off-diagonal arc makes the full support a non-clique. At uniform input one, a strictly positive solution of the matrix equation is a fixed point. Its threshold inputs are strictly positive, so the linearization there is minus the CTLN matrix. Positive stability means that every eigenvalue of the CTLN matrix over the complex numbers has strictly positive real part.

Nondegeneracy means that every nonempty principal block has nonzero determinant, and that replacing any one column of any such block by the all-ones vector also gives nonzero determinant. These are the conditions of Section 2 of Liu's preprint (arXiv:2612.00072v2).

**Theorem 1.2 (A logarithmic lower bound at every sufficiently large size).**

$$\exists a: \mathbb{R}, 0 < a \land \exists n_{0}: \mathbb{N}, \forall n: \mathbb{N}, n \geq n_{0} \longrightarrow \exists q: \mathbb{R}, a \cdot \log\left(n\right) \leq q \land \operatorname{HasWitness}\left(n, q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.exists_logarithmic_witnesses` (`✓ std3`). ∎

*Resolves.* `Problems/liu-2026-ctln-logarithmic-lower-bound` (proved) by `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.exists_logarithmic_witnesses`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"liu-2026-ctln-logarithmic-lower-bound","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.exists_logarithmic_witnesses","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Fix a natural number k at least three and use the weighted cascade core with geometric scale ratio 1024. Let $S\left(k\right)$ be the sum of its class weights and $L\left(k\right) = 16 \cdot k^{2} \cdot U\left(k, k - 1\right)$ with U the cascade level weight. The padding bound is $\left(K_{0}\right)\left(k\right) = 10 \cdot 32^{k} \cdot L\left(k\right)^{14}$ and the sum of the core weight and this padding bound is at most $2^{640 \cdot k}$.

For every n at or above that threshold, add a clone class of weight $K = n - S\left(k\right)$. Its non-edge column is zero and its non-edge row is supported only at the hub. Replacing each class by a bidirected clique of its assigned size gives exactly n vertices. The missing arc from the hub to core vertex 2 survives the replacement.

The cascade characteristic polynomial and forced-coordinate equation bound the scalar correction in the rank-one determinant formula for the padding compression. Its modulus is strictly less than one on the shifted half-plane $\Re t \leq -\frac{1}{k}$. This gives positive stability of the compression and then of the quotient for sufficiently small positive epsilon. The strictly positive limiting solve yields a positive quotient solution throughout a small positive interval. The clique blow-up lifts that solution and acts by epsilon on vectors with sum zero in every class.

Along $\delta = \frac{q \cdot \varepsilon}{1 - \varepsilon}$ with $q = k - 1$, the parameters are legal for epsilon in the common small positive interval. The nondegeneracy determinants exclude only finitely many epsilon in that interval, so the ratio stays exact.

Take $k = \left\lfloor\frac{\log_{2}\left(n\right)}{640}\right\rfloor$ for every $n \geq 2^{1920}$. Then k is at least three, the size condition holds, and the choice $q = k - 1$ satisfies $q \geq \frac{1}{1280} \cdot \log\left(n\right)$, with the natural logarithm. Each constructed ratio belongs to the set defining Liu's supremum $\left(q^{*}\right)\left(n\right)$. This proves the logarithmic lower bound asked for in Section 5 of arXiv:2612.00072v2.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.HasWitness`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCascadeExactSize.exists_logarithmic_witnesses`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascade](CtlnCascade.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds](CtlnCascadeBounds.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient](CtlnCascadePaddedQuotient.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup](CtlnCliqueBlowup.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy](CtlnNondegeneracy.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/RankOnePadding](../../LinearAlgebra/Matrix/RankOnePadding.md)
