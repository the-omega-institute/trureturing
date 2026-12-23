# Conjecture 3 on the polynomial Smith form of Adinkras

## Abstract

The five-color prism refutes the sufficiency of the integral Smith factors.

**Definition 1.1 (Conjecture 3).**

$$(claim) \Leftrightarrow (\forall W \in Type,\; [Fintype\left(W\right)] [DecidableEq\left(W\right)] \forall q \in \mathbb{N},\; \forall G \in SimpleGraph\left(W\right),\; \forall s \in Function\left(Fin\left(q + 1\right), W, W\right),\; \forall d \in Function\left(Fin\left(q + 1\right), W, \mathbb{Z}\right),\; \forall h \in Function\left(W, \mathbb{Z}\right),\; \forall e \in Equiv\left(W, Fin\left(card\left(W\right)\right)\right),\; (IsAdinkra\left(G, s, d, h\right)) \Rightarrow ((HasSmithFactors\left(reindex\left(e, signedLaplacian\left(s, d\right)\right), integerFactors\left(card\left(W\right), q + 1\right)\right)) \Rightarrow (HasSmithFactors\left(reindex\left(e, polynomialLaplacian\left(s, d, last\left(q\right)\right)\right), polynomialFactors\left(card\left(W\right), q + 1\right)\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.claim` (`✓ std3`).

*Citation.* Kevin Iga, Caroline Klivans, Jordan Kostiuk, Chi Ho Yuen (2022). *Eigenvalues and Critical Groups of Adinkras*. DOI: [10.48550/arXiv.2202.02821](https://doi.org/10.48550/arXiv.2202.02821). URL: <https://arxiv.org/abs/2202.02821v1>.

*Commentary.*

Definition 3 supplies the graph domain. The integral factor list is one on the first half and N(N−1) on the second. The polynomial list is one on the first half and 2(N−1)X+(N−1)(N−2) on the second. The source numbers the indeterminate color first. In the displayed indexing that color is last, and N is q+1. Both factor predicates require unit-determinant left and right multipliers and the complete chain of divisibility.

**Theorem 1.2 (The conjecture is false).**

$$\neg (claim)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/iga-klivans-kostiuk-yuen-adinkra-smith-conjecture-three` (refuted) by `D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"iga-klivans-kostiuk-yuen-adinkra-smith-conjecture-three","declaration_gid":"D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

Use the five-color prism of Example 6 and assign the indeterminate to its matching. The integral Smith factors are eight ones and eight twenties. The polynomial determinant has degree eight, and the characteristic-two ranks at zero and one are four and eight. Because twelve exceeds eight, those ranks rule out any polynomial Smith form.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph](AdinkraPrismGraph.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/AdinkraPrism](../../../LinearAlgebra/Matrix/AdinkraPrism.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction](../../../LinearAlgebra/Matrix/PolynomialSmithObstruction.md)
