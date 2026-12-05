# Adjacency and spectral formulas for complete graph products

## Abstract

Tensor and Cartesian complete graph products have explicit adjacency return amplitudes.

The direct product uses conjunction of adjacency in the two coordinates and yields a Kronecker product. The Cartesian product changes one coordinate along an edge and keeps the other fixed, yielding a Kronecker sum. For the complete graph of order a + 1 with a ≥ 1, the eigenvalues are a and −1, with diagonal projector weights 1/(a + 1) and a/(a + 1). For a = 0, K₁ has only the eigenvalue 0, and the projector for −1 is zero. Its weight a/(a + 1) vanishes, so the same amplitude formula applies. Tensoring the projections gives the eight direct terms. The Cartesian walk multiplies the individual return amplitudes at the same time.

In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and Exceptional is the specified residual domain.

**Theorem 1.1 (Triple amplitude).**

$$\forall a, b, c\in \mathbb{N}, \forall u\in (\operatorname{Fin}\left(a + 1\right) \times \operatorname{Fin}\left(b + 1\right)) \times \operatorname{Fin}\left(c + 1\right), \forall t\in \mathbb{R}, \operatorname{A}\left(\operatorname{Direct}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), \operatorname{K}\left(c + 1\right)\right), u, t\right) = \frac{\operatorname{E}\left(t, a \cdot b \cdot c\right) + a \cdot \operatorname{E}\left(t, -(b \cdot c)\right) + b \cdot \operatorname{E}\left(t, -(a \cdot c)\right) + c \cdot \operatorname{E}\left(t, -(a \cdot b)\right) + a \cdot b \cdot \operatorname{E}\left(t, c\right) + a \cdot c \cdot \operatorname{E}\left(t, b\right) + b \cdot c \cdot \operatorname{E}\left(t, a\right) + a \cdot b \cdot c \cdot \operatorname{E}\left(t, -(1)\right)}{(a + 1) \cdot (b + 1) \cdot (c + 1)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra.triple_amplitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra.triple_amplitude`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/PairFloor](PairFloor.md)
