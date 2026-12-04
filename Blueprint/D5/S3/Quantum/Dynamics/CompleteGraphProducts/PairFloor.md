# Exact return amplitude bounds for two complete factors

## Abstract

An exact pair return floor supports the direct triple cutoff.

The parameters a and b are the orders minus one, and the propagator at −t gives exp(itA). Corollary 35 of Monterde gives the two-factor classification and the attained bound 1/9 for two triangles. For a triangle and a four-clique it reports a numerical minimum. The symbolic lower bound 1/59 for that pair and its transpose is an exact estimate used in the direct triple argument.

For the exceptional pair, the distances of the third and fourth powers of the phase from −1 satisfy a weighted linear lower bound. A weighted Cauchy–Schwarz inequality converts that bound into the required positive quadratic lower bound on the real part.

In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and Exceptional is the specified residual domain.

**Theorem 1.1 (Exact return amplitude bounds for two complete factors).**

$$\forall a, b\in \mathbb{N}, ((1 \le a) \land (1 \le b)) \Rightarrow \forall u\in \operatorname{Fin}\left(a + 1\right) \times \operatorname{Fin}\left(b + 1\right), ((\exists d\in \mathbb{R}, (0 < d) \land (\forall t\in \mathbb{R}, (0 < t) \Rightarrow d \le \left\lVert \operatorname{A}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), u, t\right) \right\rVert)) \Leftrightarrow ((2 \le a) \land (2 \le b))) \land (\forall t\in \mathbb{R}, \frac{a \cdot b - (a + b + 1)}{(a + 1) \cdot (b + 1)} \le \left\lVert \operatorname{A}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), u, t\right) \right\rVert) \land (((a = 2) \land (b = 2)) \Rightarrow (\forall t\in \mathbb{R}, \frac{1}{9} \le \left\lVert \operatorname{A}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), u, t\right) \right\rVert) \land (\exists t\in \mathbb{R}, (0 < t) \land (\left\lVert \operatorname{A}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), u, t\right) \right\rVert = \frac{1}{9}))) \land ((((a = 2) \land (b = 3)) \lor ((a = 3) \land (b = 2))) \Rightarrow \forall t\in \mathbb{R}, \frac{1}{59} \le \left\lVert \operatorname{A}\left(\operatorname{Direct}\left(\operatorname{K}\left(a + 1\right), \operatorname{K}\left(b + 1\right)\right), u, t\right) \right\rVert)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PairFloor.direct_product_sedentariness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hermie Monterde (2023). *New results in vertex sedentariness*. DOI: [10.1016/j.disc.2025.114959](https://doi.org/10.1016/j.disc.2025.114959). URL: <https://arxiv.org/abs/2401.00362v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PairFloor.direct_product_sedentariness`
- Dependency: [D5/S3/Quantum/Dynamics/EnergyEigenstateStationarity](../EnergyEigenstateStationarity.md)
- Dependency: [D5/S3/Quantum/Dynamics/ProjectionProbabilityFlow](../ProjectionProbabilityFlow.md)
