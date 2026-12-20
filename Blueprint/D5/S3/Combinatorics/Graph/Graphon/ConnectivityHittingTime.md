# Conjecture 5.1 on graphon hitting times

## Abstract

For every fixed connected Lebesgue-measurable symmetric graphon with the lower degree tail ratio tending to zero from above, and every fixed integer K at least two, the probability of equality of the vertex-connectivity and minimum-degree hitting indices tends to one.

Let I be the unit interval. W is fixed, symmetric, Lebesgue-measurable on the square, and connected in the sense that every measurable cut with two positive-measure sides has positive cross integral. The function g is the measure of the closed integral-degree sublevel set. In the W-random process the uniform types are independent, host edges are conditionally independent given the types, and realized edges are ordered uniformly given the host. Both hitting times are first prefix indices. Vertex K-connectivity requires n>K and connectedness after any deletion of at most K−1 vertices.

**Theorem 1.1 (Conjecture 5.1 on graphon hitting times).**

$$\begin{aligned}W : I^2\to I, Symmetric(W), LebesgueMeasurable(W), Connected(W),\\\lim_{t\to0^{+}} g_W(t)/t=0\\\implies \forall K \in \mathbb{N}, K \ge 2 \implies \lim_{n\to\infty} P_W(\tau_{K-conn}(W)=\tau_K(W))=1.\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/ConnectivityHittingTime.graphon_conjecture_5_1` (`✓ std3`). ∎

*Resolves.* `Problems/gacitua-kiwi-pavez-2026-graphon-connectivity-hitting-time` (proved) by `D5/S3/Combinatorics/Graph/Graphon/ConnectivityHittingTime.graphon_conjecture_5_1`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gacitua-kiwi-pavez-2026-graphon-connectivity-hitting-time","declaration_gid":"D5/S3/Combinatorics/Graph/Graphon/ConnectivityHittingTime.graphon_conjecture_5_1","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Constanza Gacitúa Fuentes, Marcos Kiwi, Matías Pavez-Signé (2026). *Graphon hitting times: connectivity and minimum degree*. DOI: [10.48550/arXiv.2611.33540](https://doi.org/10.48550/arXiv.2611.33540). URL: <https://arxiv.org/abs/2611.33540v1>.

*Commentary.*

For every fixed connected Lebesgue-measurable symmetric graphon with the lower degree tail ratio tending to zero from above, and every fixed integer K at least two, the probability of equality of the vertex-connectivity and minimum-degree hitting indices tends to one. A symmetric measurable representative preserves all relevant degree, cut and distinct-pair sampling quantities almost everywhere. The proof gives a common finite hit with probability tending to one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/ConnectivityHittingTime.graphon_conjecture_5_1`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/PriorityProcess](PriorityProcess.md)
