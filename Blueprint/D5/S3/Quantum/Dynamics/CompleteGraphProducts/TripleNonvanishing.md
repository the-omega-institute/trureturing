# Direct triple nonvanishing at all real times

## Abstract

Direct triple return amplitudes are nonzero when every order exceeds two.

When both orders are at least three, the pair return modulus has a uniform lower bound of 1/59 over all vertices and real times. If the third shifted order c is at least 60, the triple recurrence is the weighted sum of the pair amplitude at ct and c times the pair amplitude at −t, divided by c + 1. The pair modulus is at most one, so the second summand strictly dominates the first.

For smaller shifted orders, sort the parameters. Use signed dominance when the final spectral weight is greater than the sum of the others. A common prime divisor gives the published sufficient case. The remaining sorted triples use the finite reciprocal certificates. The spectrum formula transfers nonvanishing to the exact return amplitude.

In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and Exceptional is the specified residual domain.

**Theorem 1.1 (Pair floor of orders).**

$$\forall a, b\in \mathbb{N}, ((2 \le a) \land (2 \le b)) \Rightarrow \forall u\in \operatorname{Fin}\left(a + 1\right) \times \operatorname{Fin}\left(b + 1\right), \forall t\in \mathbb{R}, \frac{1}{59} \le \left\lVert \operatorname{A}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), u, t\right) \right\rVert$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing.pair_floor_of_orders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hermie Monterde (2023). *New results in vertex sedentariness*. DOI: [10.1016/j.disc.2025.114959](https://doi.org/10.1016/j.disc.2025.114959). URL: <https://arxiv.org/abs/2401.00362v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

**Theorem 1.2 (Triple nonzero).**

$$\forall a, b, c\in \mathbb{N}, ((2 \le a) \land (2 \le b) \land (2 \le c)) \Rightarrow \forall u\in (\operatorname{Fin}\left(a + 1\right) \times \operatorname{Fin}\left(b + 1\right)) \times \operatorname{Fin}\left(c + 1\right), \forall t\in \mathbb{R}, \operatorname{A}\left(\operatorname{Direct}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), \operatorname{K}\left(c + 1\right)\right), u, t\right) \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing.triple_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing.pair_floor_of_orders`
- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleNonvanishing.triple_nonzero`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor](CommonDivisor.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FiniteCertificate](FiniteCertificate.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra](GraphSpectra.md)
