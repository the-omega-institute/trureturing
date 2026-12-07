# Fixed-ratio CTLN nondegeneracy

## Abstract

Nondegeneracy on every open interval at a fixed legal CTLN inhibition ratio.

The real matrix N is indexed by a finite set. For a CTLN graph it has zero diagonal and binary entries, with a one at row i and column j for a missing arc from j to i. The finite-exception argument of Section 2, Lemma 2.1 works for any real N.

**Definition 1.1 (Matrix at fixed ratio).**

$$A\left(\varepsilon\right) = \varepsilon \cdot I + \left(1 - \varepsilon\right) \cdot J + \left(\frac{q \cdot \varepsilon}{1 - \varepsilon} + \varepsilon\right) \cdot N$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.ctlnMatrix` (`✓ std3`).

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

I is the identity and J is the all-ones matrix. Along $\delta = \frac{q \cdot \varepsilon}{1 - \varepsilon}$, the ratio $\frac{\delta \cdot \left(1 - \varepsilon\right)}{\varepsilon} = q$ is exact for $0 < \varepsilon < 1$. On this interval the CTLN conditions $0 < \delta \land \varepsilon < \frac{\delta}{1 + \delta}$ reduce to $1 < q$. Indeed the second inequality is equivalent to $\varepsilon < \delta \cdot \left(1 - \varepsilon\right)$ when delta is positive.

**Definition 1.2 (Principal and replacement determinants).**

$$\operatorname{Nondegenerate}\left(A\right) \iff \forall s \neq \emptyset, (\operatorname{det}\left(B_{s}\right) \ne 0 \land \forall j \in s, \operatorname{det}\left(\left(B_{s}\right)^{\mathbf{1}\left(j\right)}\right) \ne 0)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.Nondegenerate` (`✓ std3`).

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

For each nonempty set s, $B_{s}$ is the principal block on s and $\left(B_{s}\right)^{\mathbf{1}\left(j\right)}$ replaces its column j by $\mathbf{1}$.

**Theorem 1.3 (Finitely many exceptional parameters).**

$$\operatorname{Finite}\left(\{\varepsilon \in (0, 1) \mid \neg \operatorname{Nondegenerate}\left(A\left(\varepsilon\right)\right)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.finite_degenerate_parameters` (`✓ std3`). ∎

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Fix q greater than one. For each nonempty principal block, multiply the matrix by $1 - \varepsilon$ to obtain polynomial entries. A replaced column must also be scaled to $\left(1 - \varepsilon\right) \cdot \mathbf{1}$. For a block of size m, both cleared determinants then acquire the factor $\left(1 - \varepsilon\right)^{m}$ at each epsilon distinct from one.

At the algebraic test point $\varepsilon = 1 + q$, outside the legal interval, the coefficient of N cancels and the block is $\left(1 + q\right) \cdot I - q \cdot J$. For a block of size m, its row sum is $1 - \left(m - 1\right) \cdot q$. This is one for a singleton and negative for larger blocks. The other eigenvalue is $1 + q$ on the zero-sum space. The block is therefore invertible, and its solution at uniform input is the constant vector given by the reciprocal row sum. Cramer's rule gives a nonzero determinant for every replacement. This makes each cleared polynomial nonzero, so their finitely many root sets have finite union.

**Theorem 1.4 (Avoiding the exceptional set).**

$$\exists \varepsilon \in (a, b), \operatorname{Nondegenerate}\left(A\left(\varepsilon\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.exists_nondegenerate_in_Ioo` (`✓ std3`). ∎

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Keep q greater than one fixed and take $a < b$ with $(a, b) \subseteq (0, 1)$. The interval is infinite, so it contains an epsilon outside the finite exceptional set at that exact ratio.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.Nondegenerate`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.ctlnMatrix`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.exists_nondegenerate_in_Ioo`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.finite_degenerate_parameters`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup](CtlnCliqueBlowup.md)
