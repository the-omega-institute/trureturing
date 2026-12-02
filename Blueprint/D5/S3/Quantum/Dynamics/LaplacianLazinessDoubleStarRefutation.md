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

**Definition 1.4 (Integer polynomial evaluation).**

$$\operatorname{polynomial}\left(c, x\right) = \sum_{k\in\operatorname{Fin}\left(d\right)} \operatorname{c}\left(k\right) \cdot x^{k}$$

*Formalization.* `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.polynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every ring R, natural d, integer coefficient function c on Fin d and x in R, evaluate the ascending coefficients after casting them into R.

**Definition 1.5 (Polynomial on eigenvalue pairs).**

$$\operatorname{pairPolynomial}\left(K, x, y\right) = \sum_{r\in\operatorname{Fin}\left(d\right)} \sum_{s\in\operatorname{Fin}\left(d\right)} \operatorname{K}\left(r, s\right) \cdot x^{r} \cdot y^{s}$$

*Formalization.* `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.pairPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every commutative ring R, natural d, integer matrix K on Fin d and x,y in R, evaluate the two-variable polynomial with coefficients cast into R.

**Definition 1.6 (Diagonal matrix moments).**

$$\operatorname{momentSum}\left(A, K\right) = \sum_{v\in\operatorname{Fin}\left(n\right)} \sum_{r\in\operatorname{Fin}\left(d\right)} \sum_{s\in\operatorname{Fin}\left(d\right)} \operatorname{K}\left(r, s\right) \cdot (A^{r})_{v,v} \cdot (A^{s})_{v,v}$$

*Formalization.* `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.momentSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every commutative ring R, natural n,d, matrix A on Fin n over R and integer matrix K on Fin d, contract the cast coefficients with the two diagonal power entries at each vertex.

**Theorem 1.7 (Matrix power table verification).**

$$((\operatorname{T}\left(0\right) = 1) \land (\forall k \in \operatorname{Fin}\left(d\right),\; \operatorname{T}\left(k + 1\right) = \operatorname{T}\left(k\right) \cdot L)) \Rightarrow (\forall k \in \mathbb{N},\; (k < d + 1) \Rightarrow (L^{k} = \operatorname{T}\left(k\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.matrix_pow_eq_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n,d, integer square matrix L of dimension n and table T indexed by Fin(d+1), the identity row and successive products certify each power of L with exponent less than d+1.

**Theorem 1.8 (Exact Laplacian trace certificate).**

$$((\operatorname{polynomial}\left(q, L\right) = 0) \land ((\forall x \in \mathbb{R},\; \forall y \in \mathbb{R},\; (x - y) \cdot \operatorname{pairPolynomial}\left(K, x, y\right) = \operatorname{polynomial}\left(q, x\right) \cdot \operatorname{polynomial}\left(B, y\right) - \operatorname{polynomial}\left(q, y\right) \cdot \operatorname{polynomial}\left(B, x\right)) \land ((\forall x \in \mathbb{R},\; \operatorname{pairPolynomial}\left(K, x, x\right) = s + \operatorname{polynomial}\left(q, x\right) \cdot \operatorname{polynomial}\left(W, x\right)) \land (\operatorname{momentSum}\left(L, K\right) = m)))) \Rightarrow (s \cdot \operatorname{laziness}\left(G\right) = m)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.laziness_of_integer_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all natural n,d,e,b,w, take a simple graph G on Fin n with decidable adjacency, its integer Laplacian L, an integer matrix K on Fin d, integer coefficient functions q,B,W on Fin e, Fin b, Fin w, and integer scale s and moment m. The two real polynomial identities enforce a scaled equality indicator on the roots of the annihilator. The exact integer moment contraction gives the scaled laziness, including whole repeated eigenspaces. Both refutations consume this certificate.

**Theorem 1.9 (A strict nineteen-vertex counterexample).**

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
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.laziness_of_integer_certificate`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.matrix_pow_eq_table`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.momentSum`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.pairPolynomial`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.polynomial`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation.result`
- Dependency: [D5/S3/Quantum/Dynamics/LaplacianPeakTransferTrees](LaplacianPeakTransferTrees.md)
