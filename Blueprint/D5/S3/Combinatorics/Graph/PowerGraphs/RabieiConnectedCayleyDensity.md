# Connected Cayley intersection density for three cyclic factors

## Abstract

The connected intersection density for a rank-two primary group times a coprime cyclic factor is the maximum over explicit order and height layers.

**Definition 1.1 (The parameter formula).**

$$\forall p \in \mathbb{N},\; \forall q \in \mathbb{N},\; \forall u \in \mathbb{N},\; \forall v \in \mathbb{N},\; \forall a \in \mathbb{N},\; (\operatorname{Prime}\left(p\right), \operatorname{Prime}\left(q\right), p \ne q, 1 \le u \le v, 2 \le v, 1 \le a) \Rightarrow \operatorname{connectedDensity}\left((C_{p^{u}} \times C_{p^{v}}) \times C_{q^{a}}\right) = \operatorname{closedDensity}\left(p, q, u, v, a\right) \land \operatorname{card}\left(\operatorname{candidateIndices}\left(p, q, u, v, a\right)\right) \le 2(1+v(v-1)(a+1))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

Printed page 14 reads “Open problem. Let p and q be distinct primes, and let 1 ≤ u ≤ v and a ≥ 1. Find a closed formula for the connected intersection density $\left(\rho_{\operatorname{gen}}\right)\left((C_{p^{u}} \times C_{p^{v}}) \times C_{q^{a}}\right)$ in terms of p, q, u, v, a.”

The cyclic factors have orders pᵘ, pᵛ and qᵃ. Definition 1.4 maximizes the ordinary power-graph intersection density over inverse-closed generating sets omitting zero. AFTD OP-2165 proves the case u = v = 1.

**Theorem 1.2 (Exact connected intersection density for v ≥ 2).**

$$\forall p \in \mathbb{N},\; \forall q \in \mathbb{N},\; \forall u \in \mathbb{N},\; \forall v \in \mathbb{N},\; \forall a \in \mathbb{N},\; (\operatorname{Prime}\left(p\right), \operatorname{Prime}\left(q\right), p \ne q, 1 \le u \le v, 2 \le v, 1 \le a) \Rightarrow \operatorname{connectedDensity}\left((C_{p^{u}} \times C_{p^{v}}) \times C_{q^{a}}\right) = \operatorname{closedDensity}\left(p, q, u, v, a\right) \land \operatorname{card}\left(\operatorname{candidateIndices}\left(p, q, u, v, a\right)\right) \le 2(1+v(v-1)(a+1))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.result` (`✓ std3`). ∎

*Resolves.* `Problems/rabiei-iranmanesh-2026-connected-cayley-density` (proved) by `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rabiei-iranmanesh-2026-connected-cayley-density","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zahra Rabiei and Mohammad A. Iranmanesh (2026). *Connected Cayley Approximation of Power Graphs of Finite Groups*. DOI: [10.48550/arXiv.2611.26732](https://doi.org/10.48550/arXiv.2611.26732). URL: <https://arxiv.org/abs/2611.26732v1>.

*Commentary.*

The formula and candidate bound hold for distinct primes p and q with 1 ≤ u ≤ v, 2 ≤ v and 1 ≤ a. AFTD OP-2165 proves u = v = 1, so the two results cover the published parameters.

Two independent directions modulo p are necessary in any generating set. They lie in distinct inverse orbits. A primitive involution requires p = 2 and u = 1, and both selected orbits cannot be singletons since their second reductions would vanish. The resulting primitive part can be replaced by a standard set of the same cardinality and at least the same total weight. At the optimal average, the excess of a weight is its difference from that average. All nonnegative excesses are included by a single threshold. The remaining elements have nonpositive excess and can be discarded outside the two selected orbits. Conversely, the high set and each standard primitive pattern generate together, giving every candidate as an attained density.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity.result`
- Dependency: [D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity/LocalWeights](RabieiConnectedCayleyDensity/LocalWeights.md)
