# Negative wedge interactions can satisfy the two-star GHS inequality

## Abstract

A generalized two-star model with negative wedge interactions satisfies GHS.

**Definition 1.1 (The necessity question in Remark 3.11).**

$$\operatorname{TwoStarGhsSignNecessityRefutation.claim} \Leftrightarrow \left(\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(\forall a \in E_{n} \to \left(E_{n} \to \mathbb{R}\right),\; \forall h \in E_{n} \to \mathbb{R},\; \left(\forall i \in E_{n},\; \forall j \in E_{n},\; W\left(i, j\right) \Rightarrow a\left(i, j\right) = a\left(j, i\right)\right) \Rightarrow \left(\left(\forall i \in E_{n},\; \forall j \in E_{n},\; \forall k \in E_{n},\; u_{3}\left(i, j, k\right) \le 0\right) \Rightarrow \left(\left(\forall i \in E_{n},\; \forall j \in E_{n},\; 0 \le a\left(i, j\right)\right) \land \left(\forall i \in E_{n},\; 0 \le h\left(i\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alessandra Bianchi; Francesca Collet; Elena Magnanini (2022). *The GHS and other correlation inequalities for the two-star model*. DOI: [10.30757/ALEA.v19-64](https://doi.org/10.30757/ALEA.v19-64). URL: <https://arxiv.org/abs/2107.08889v2>.

*Commentary.*

The ordered endpoint subtype represents the edges of the complete graph on n vertices. The predicate W(i,j) says two distinct edges share a vertex. The question asks whether all third cumulants being nonpositive forces all interaction entries and fields to be nonnegative.

The energy is the sum of field terms h(i)x(i) plus the sum of interaction terms a(i,j)x(i)x(j) over ordered wedges divided by 2n. The Gibbs weight is the exponential of this energy divided by the sum of exponentials over all Boolean edge configurations. The third Ursell function is the triple moment minus the three products of a marginal and its complementary pair moment, plus twice the product of the three marginals. The triple of indices may repeat an edge.

**Theorem 1.2 (A counterexample on three vertices).**

$$\neg \operatorname{TwoStarGhsSignNecessityRefutation.claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alessandra Bianchi; Francesca Collet; Elena Magnanini (2022). *The GHS and other correlation inequalities for the two-star model*. DOI: [10.30757/ALEA.v19-64](https://doi.org/10.30757/ALEA.v19-64). URL: <https://arxiv.org/abs/2107.08889v2>.

*Commentary.*

Set n to three, every interaction entry to −1 and every field to 1/3. With normalized ordered interaction matrix J, the energy change under complementation is the sum of (h(i) + half the row sum of J) times (1 − 2x(i)). The row sum is −2/3 at each edge, so the energy change vanishes.

Complementing every edge preserves the Gibbs law and negates each centered edge indicator. The third cumulant is the expectation of a product of three such indicators, so it is zero, including when indices repeat. For instance, the two edges {0,1} and {0,2} form a wedge with coefficient −1.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation.claim`
- Truth anchor: `D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation.result`
