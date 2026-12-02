# The double-star maximum fails

## Abstract

A connected and co-connected graph on nineteen vertices beats the double star.

The graph is simple and unweighted. Its Laplacian is D-A, and laziness is the trace of the sum of Hadamard squares of the orthogonal projectors onto the distinct Laplacian eigenspaces.

**Definition 1.1 (laziness).**

$$\forall n \in \mathbb{N},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], \operatorname{laziness}\left(G\right) = \operatorname{trace}\left(\sum_{t\in\operatorname{distinctEigenvalues}\left(\operatorname{lapMatrix}\left(G, \mathbb{R}\right)\right)} \operatorname{lapIdempotent}\left(G, t\right)\circ\operatorname{lapIdempotent}\left(G, t\right)\right)$$

*Formalization.* `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.laziness` (`✓ std3`).

*Citation.* Amulya Mohan; Christino Tamon; Yichi Xu; Hanmeng Zhan (2026). *Laziness of Quantum Walks on Graphs*. DOI: [10.48550/arXiv.2608.20739](https://doi.org/10.48550/arXiv.2608.20739). URL: <https://arxiv.org/abs/2608.20739v1>.

*Commentary.*

Section 1 defines laziness as the unnormalized trace of the sum of Hadamard squares of the Laplacian eigenspace projectors. The summation runs over the image of the indexed Laplacian eigenvalues, so each distinct eigenvalue occurs once.

**Definition 1.2 (doubleStar).**

$$\forall n \in \mathbb{N},\; (4 \le n) \Rightarrow (\operatorname{doubleStar}\left(n\right) = \operatorname{DS}\left(n - 3, 1\right))$$

*Formalization.* `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.doubleStar` (`✓ std3`).

*Citation.* Amulya Mohan; Christino Tamon; Yichi Xu; Hanmeng Zhan (2026). *Laziness of Quantum Walks on Graphs*. DOI: [10.48550/arXiv.2608.20739](https://doi.org/10.48550/arXiv.2608.20739). URL: <https://arxiv.org/abs/2608.20739v1>.

*Commentary.*

For n at least four, the vertices below n-3 are leaves of the centre n-3. The centres n-3 and n-2 are adjacent. The remaining vertex n-1 is the single leaf of the centre n-2. The relation is symmetrized and made irreflexive.

**Definition 1.3 (claim).**

$$claim \Leftrightarrow (\forall n \in \mathbb{N},\; (4 \le n) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], (\operatorname{Connected}\left(G\right)) \Rightarrow ((\operatorname{Connected}\left(\operatorname{compl}\left(G\right)\right)) \Rightarrow (\operatorname{laziness}\left(G\right) \le \operatorname{laziness}\left(\operatorname{doubleStar}\left(n\right)\right)))))$$

*Formalization.* `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.claim` (`✓ std3`).

*Citation.* Amulya Mohan; Christino Tamon; Yichi Xu; Hanmeng Zhan (2026). *Laziness of Quantum Walks on Graphs*. DOI: [10.48550/arXiv.2608.20739](https://doi.org/10.48550/arXiv.2608.20739). URL: <https://arxiv.org/abs/2608.20739v1>.

*Commentary.*

Mohan, Tamon, Xu and Zhan, arXiv:2608.20739v1, Section 8(i), asks whether DS(n-3,1) is the laziest connected graph on n vertices whose complement is connected. The displayed predicate keeps every quantifier, the two connectivity hypotheses, the Laplacian measure, and the non-strict comparison.

**Theorem 1.4 (A strict nineteen-vertex counterexample).**

$$\neg (claim)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/mohan-tamon-xu-zhan-laplacian-laziness-double-star` (refuted) by `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mohan-tamon-xu-zhan-laplacian-laziness-double-star","declaration_gid":"D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amulya Mohan; Christino Tamon; Yichi Xu; Hanmeng Zhan (2026). *Laziness of Quantum Walks on Graphs*. DOI: [10.48550/arXiv.2608.20739](https://doi.org/10.48550/arXiv.2608.20739). URL: <https://arxiv.org/abs/2608.20739v1>.

*Commentary.*

The witness has fourteen twin vertices 0 through 13 and vertices a=14, c=15, u=16, v=17 and w=18. Every twin is adjacent to a and c. The other edges are ac, au, cu, uv and cw. Both the graph and its complement are connected. The integer polynomial calculation gives 47862967811734962/2972595206392903 for the witness and 6685885/415568 for DS(16,1), with positive difference 44011374218449901/3421926439696082864. The polynomial on pairs of eigenvalues equals its scale on the diagonal and vanishes on unequal pairs. Applying it to diagonal entries of Laplacian powers includes every cross term inside repeated eigenspaces.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.claim`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.doubleStar`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.laziness`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.result`
- Dependency: [D5/S3/Quantum/Dynamics/LaplacianPeakTransferTrees](LaplacianPeakTransferTrees.md)
