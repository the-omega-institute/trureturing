# Weighted CTLN clique blow-ups

## Abstract

Graph, quotient, positivity, and stability of a weighted CTLN clique blow-up.

Each class i of a finite class set has a natural size $p_{i}$. Vertices are pairs consisting of a class and a vertex in that class. With rows as targets and columns as sources, the full non-edge matrix $N^{*}$ copies $N$ along both class indices. An arc joins distinct vertices when its target-source entry is zero. A binary class matrix with zero diagonal gives a bidirected clique inside each class. If every size is positive, any missing arc between distinct classes survives.

**Theorem 1.1 (Vertex count).**

$$n = \sum_{i} p_{i}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.card_vertex` (`✓ std3`). ∎

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The classes are disjoint. Zero-sized classes contribute zero to the sum.

**Definition 1.2 (Full matrix).**

$$A = \varepsilon \cdot I + \left(1 - \varepsilon\right) \cdot J + \left(\delta + \varepsilon\right) \cdot N^{*}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.blowupMatrix` (`✓ std3`).

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

For a loopless graph, $A = I - W$ is the CTLN matrix of Section 2, equation (3). Here J is the all-ones matrix and I is the identity in the relevant dimension. At input one, a strictly positive real solution of $A \cdot x = \mathbf{1}$ is a full-support fixed point. Its Jacobian is $-A$.

**Definition 1.3 (Class quotient).**

$$Q = \varepsilon \cdot I + \left(1 - \varepsilon\right) \cdot \mathbf{1} \cdot p^{T} + \left(\delta + \varepsilon\right) \cdot N \cdot D_{p}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.quotientMatrix` (`✓ std3`).

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Equation (4) weights the source columns of the non-edge matrix by right multiplication with $D_{p}$, the diagonal of class sizes. The matrix formulas make sense over a commutative ring for arbitrary parameters and class matrices.

**Theorem 1.4 (Action on class-constant vectors).**

$$A \cdot L\left(y\right) = L\left(Q \cdot y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.blowupMatrix_mulVec_lift` (`✓ std3`). ∎

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The lift L gives each vertex the coordinate of its class. Each class sum of a lifted vector is the class size times its coordinate. The same action formula shows that A acts by epsilon on vectors whose sum in every class is zero.

**Theorem 1.5 (Real solutions at uniform input).**

$$(\forall i, p_{i} > 0) \land \varepsilon \ne 0 \longrightarrow (A \cdot x = \mathbf{1} \iff \exists y, (Q \cdot y = \mathbf{1} \land x = L\left(y\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.blowupMatrix_mulVec_one_iff` (`✓ std3`). ∎

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Assume every class size is positive and epsilon is nonzero. For each real vector x, subtracting two rows of the full equation in the same class gives epsilon times the difference of the corresponding entries. Thus every solution is class-constant. Taking one representative per class recovers the quotient equation.

**Theorem 1.6 (Strict positivity transfers).**

$$(\forall i, p_{i} > 0) \land \varepsilon > 0 \longrightarrow ((\exists x > 0, A \cdot x = \mathbf{1}) \iff (\exists y > 0, Q \cdot y = \mathbf{1}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.exists_positive_solution_iff` (`✓ std3`). ∎

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

The existence equivalence is over real vectors with coordinatewise strict positivity, positive class sizes, and strictly positive epsilon. The lift preserves positivity and representatives recover it in the quotient.

**Theorem 1.7 (Positive stability transfers).**

$$(\forall i, p_{i} > 0) \land \varepsilon > 0 \longrightarrow ((\forall z \in \mathbb{C}, \Re z \leq 0 \longrightarrow \operatorname{det}\left(z \cdot I - A\right) \ne 0) \iff (\forall z \in \mathbb{C}, \Re z \leq 0 \longrightarrow \operatorname{det}\left(z \cdot I - Q\right) \ne 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.positiveStable_blowupMatrix_iff` (`✓ std3`). ∎

*Citation.* Weida Liu (2026). *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*. DOI: [10.48550/arXiv.2612.00072](https://doi.org/10.48550/arXiv.2612.00072). URL: <https://arxiv.org/abs/2612.00072v2>.

*Commentary.*

Both matrices are complex, with real parameters cast into the complex numbers. Assume positive class sizes and strictly positive epsilon. A quotient eigenvector lifts to a full eigenvector. Class averages send a full eigenvector to a quotient eigenvector whenever its average is nonzero. In the zero-average case the only possible eigenvalue is epsilon.

Liu's Lemma 2.2 expresses the two invariant subspaces by the characteristic polynomial factorization $\left(chi_{A}\right)\left(X\right) = \left(X - \varepsilon\right)^{n - m} \cdot \left(chi_{Q}\right)\left(X\right)$, where m is the number of classes. The declaration states the determinant nonvanishing equivalence on the closed left half-plane.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.blowupMatrix`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.blowupMatrix_mulVec_lift`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.blowupMatrix_mulVec_one_iff`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.card_vertex`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.exists_positive_solution_iff`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.positiveStable_blowupMatrix_iff`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CtlnCliqueBlowup.quotientMatrix`
