# Pointwise classification and positive-time zeros

## Abstract

An order two factor is the exact obstruction to sedentariness for up to three factors.

With an order-two factor, the direct triple frequencies occur in opposite pairs with equal weights. The resulting real cosine sum starts at one and has zero integral over a full period. Continuity gives a positive-time zero. The Cartesian return at π/2 vanishes in its order-two factor.

When all direct triple orders are at least three, the return amplitude is continuous, periodic and never vanishes. The modulus on one closed period therefore has a strictly positive minimum. The Cartesian product uses the positive floors of its factors.

In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and Exceptional is the specified residual domain.

**Theorem 1.1 (Triple zero of two).**

$$\forall a, b, c\in \mathbb{N}, ((1 \le a) \land (1 \le b) \land (1 \le c)) \Rightarrow ((a = 1) \lor (b = 1) \lor (c = 1)) \Rightarrow \forall u\in (\operatorname{Fin}\left(a + 1\right) \times \operatorname{Fin}\left(b + 1\right)) \times \operatorname{Fin}\left(c + 1\right), \exists t\in \mathbb{R}, (0 < t) \land (\operatorname{A}\left(\operatorname{Direct}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), \operatorname{K}\left(c + 1\right)\right), u, t\right) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification.triple_zero_of_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

**Theorem 1.2 (Tensor triple sedentary iff).**

$$\forall a, b, c\in \mathbb{N}, ((1 \le a) \land (1 \le b) \land (1 \le c)) \Rightarrow \forall u\in (\operatorname{Fin}\left(a + 1\right) \times \operatorname{Fin}\left(b + 1\right)) \times \operatorname{Fin}\left(c + 1\right), (\operatorname{S}\left(\operatorname{Direct}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), \operatorname{K}\left(c + 1\right)\right), u\right)) \Leftrightarrow ((2 \le a) \land (2 \le b) \land (2 \le c))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification.tensor_triple_sedentary_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

**Theorem 1.3 (Box triple sedentary iff).**

$$\forall a, b, c\in \mathbb{N}, ((1 \le a) \land (1 \le b) \land (1 \le c)) \Rightarrow \forall u\in (\operatorname{Fin}\left(a + 1\right) \times \operatorname{Fin}\left(b + 1\right)) \times \operatorname{Fin}\left(c + 1\right), (\operatorname{S}\left(\operatorname{Box}\left(\operatorname{Box}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), \operatorname{K}\left(c + 1\right)\right), u\right)) \Leftrightarrow ((2 \le a) \land (2 \le b) \land (2 \le c))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification.box_triple_sedentary_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hermie Monterde (2023). *Sedentariness in quantum walks*. DOI: [10.1007/s11128-023-04011-3](https://doi.org/10.1007/s11128-023-04011-3). URL: <https://arxiv.org/abs/2303.06297v3>.

*Commentary.*

The statement uses the graph and parameter conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification.box_triple_sedentary_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification.tensor_triple_sedentary_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification.triple_zero_of_two`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing](TripleNonvanishing.md)
