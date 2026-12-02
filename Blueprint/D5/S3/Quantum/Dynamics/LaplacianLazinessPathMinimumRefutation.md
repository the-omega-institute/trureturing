# The path minimum fails

## Abstract

A sixteen-vertex Cartesian product has lower Laplacian laziness than the path.

**Definition 1.1 (The proposed universal minimum).**

$$claim \Leftrightarrow (\forall n \in \mathbb{N},\; (1 \le n) \Rightarrow (\forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)], \operatorname{laziness}\left(\operatorname{pathGraph}\left(n\right)\right) \le \operatorname{laziness}\left(G\right)))$$

*Formalization.* `D5/S3/Quantum/Dynamics/LaplacianLazinessPathMinimumRefutation.claim` (`✓ std3`).

*Citation.* Amulya Mohan; Christino Tamon; Yichi Xu; Hanmeng Zhan (2026). *Laziness of Quantum Walks on Graphs*. DOI: [10.48550/arXiv.2608.20739](https://doi.org/10.48550/arXiv.2608.20739). URL: <https://arxiv.org/abs/2608.20739v1>.

*Commentary.*

Mohan, Tamon, Xu and Zhan ask in Section 8(ii) of arXiv:2608.20739v1, PDF page 46, whether the path minimizes the Laplacian average-mixing trace among all graphs of its order. SimpleGraph.pathGraph n is the consecutive-label path on Fin n. The reused laziness definition takes the trace of the sum of Hadamard squares of the full orthogonal eigenspace projectors for the real Laplacian D-A. The quantifier includes disconnected graphs.

**Theorem 1.2 (A strict counterexample at order sixteen).**

$$\neg (claim)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/LaplacianLazinessPathMinimumRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/mohan-tamon-xu-zhan-laplacian-laziness-path-minimum` (refuted) by `D5/S3/Quantum/Dynamics/LaplacianLazinessPathMinimumRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mohan-tamon-xu-zhan-laplacian-laziness-path-minimum","declaration_gid":"D5/S3/Quantum/Dynamics/LaplacianLazinessPathMinimumRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amulya Mohan; Christino Tamon; Yichi Xu; Hanmeng Zhan (2026). *Laziness of Quantum Walks on Graphs*. DOI: [10.48550/arXiv.2608.20739](https://doi.org/10.48550/arXiv.2608.20739). URL: <https://arxiv.org/abs/2608.20739v1>.

*Commentary.*

The witness is the Cartesian product of the complement of the eight-vertex path with the two-vertex complete graph. Label (i,a) by 2i+a. In each layer, base positions at distance at least two are adjacent. Between layers, only vertices with the same base position are adjacent.

The integer certificate checks a degree-sixteen annihilator on each actual graph Laplacian, together with the polynomial identity for equal and unequal eigenvalue pairs and the diagonal moment contraction. It gives laziness 11/8 for the witness and 23/16 for the path, a strict gap of 1/16. The equality polynomial counts every pair of eigenbasis vectors in a repeated eigenspace.

Godsil established the path mixing formula, also given by Coutinho and Godsil in Theorem 15.9.1 of Graph Spectra and Continuous Quantum Walks. Mohan et al. state the product, complement and path facts in Theorem 2.3, Lemma 2.5 and Theorems 2.8–2.9. GPT Pro proposed the complement-path product and the dyadic spectrum separation argument recorded in issue #13090. The Lean statement uses the fixed-order witness.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessPathMinimumRefutation.claim`
- Truth anchor: `D5/S3/Quantum/Dynamics/LaplacianLazinessPathMinimumRefutation.result`
- Dependency: [D5/S3/Quantum/Dynamics/LaplacianLazinessDoubleStarRefutation](LaplacianLazinessDoubleStarRefutation.md)
