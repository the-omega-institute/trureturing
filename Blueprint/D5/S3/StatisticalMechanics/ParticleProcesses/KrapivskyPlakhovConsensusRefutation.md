# Finite consensus on the Wagner graph

## Abstract

The Wagner graph admits finite-time consensus almost surely under independent uniform edge sampling, refuting spanning-cube necessity at eight vertices.

**Definition 1.1 (Spanning-cube necessity at eight vertices).**

$$\forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(8\right)\right),\; \operatorname{Connected}\left(G\right) \Rightarrow \left(\left(\neg \operatorname{HasSpanningCube}\left(G\right)\right) \Rightarrow \left(\forall x \in \operatorname{State},\; \operatorname{GeneralPosition}\left(x\right) \Rightarrow \operatorname{tapeLaw}\left(G, \{omega \mid \operatorname{ReachesConsensus}\left(x, omega\right)\}\right) = 0\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.claim` (`✓ std3`).

*Citation.* P. L. Krapivsky and A. Yu. Plakhov (2025). *Finite-time consensus in a compromise process*. URL: <https://arxiv.org/abs/2509.01024v3>.

*Commentary.*

In arXiv v3, §VII, p. 8, Krapivsky and Plakhov assert that finite-time consensus is never reached for the other connected graphs on a power of two vertices. At eight vertices, the source implies probability zero on each connected graph lacking a spanning three-dimensional cube. A spanning cube is a vertex bijection taking every cube edge to a graph edge. General position follows equation (3), p. 2. For each integer vector z, vanishing of both the sum of its entries and their scalar product with x implies that every entry of z is zero. The law samples unordered edges independently and uniformly. Reaching consensus means equality of all vertex opinions at some finite draw count.

**Theorem 1.2 (Refutation on eight vertices).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/krapivsky-plakhov-2025-spanning-cube-necessity` (refuted) by `D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"krapivsky-plakhov-2025-spanning-cube-necessity","declaration_gid":"D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* P. L. Krapivsky and A. Yu. Plakhov (2025). *Finite-time consensus in a compromise process*. URL: <https://arxiv.org/abs/2509.01024v3>.

*Acknowledgement.* Guodong Shi, Bo Li, Mikael Johansson, and Karl H. Johansson (2015). *Finite-time Convergent Gossiping*. URL: <https://arxiv.org/abs/1206.0992v6>.

*Commentary.*

The witness is the repository's Wagner graph with the vertices relabelled. Its twelve edges are the cycles 0–1–2–3–0 and 4–5–6–7–4, joined by 04, 15, 27 and 36. The cycles and matching give connectivity. A spanning cube would exhaust the twelve edges and give a two-colouring. The five-cycle 0–1–2–7–4–0 rules out that colouring.

The word 01, 23, 12, 30, 45, 67, 56, 74, 04, 15, 27, 36 assigns the global mean to each vertex from every real initial state. Its first eight updates average the two squares separately. Its final four match all vertices across the squares. This uses the arbitrary matching construction described by Shi, Li, Mikael Johansson and Karl H. Johansson in §2.4, pp. 8–9.

The probability space groups consecutive iid draws into independent blocks of length twelve. The word has probability 12 to the power minus 12 in each block. The second Borel–Cantelli lemma gives an almost-sure occurrence and the end of that block works simultaneously for all initial states. For a general-position witness take entries given by the first eight powers of the base-two Liouville number. A vanishing integer scalar product would give an integer polynomial vanishing at a transcendental number, so every coefficient is zero.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.claim`
- Truth anchor: `D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube/EdgeExpansion](../../Combinatorics/Graph/Hypercube/EdgeExpansion.md)
- Dependency: [D5/S3/Quantum/Contextuality/EightVertexQutritBound](../../Quantum/Contextuality/EightVertexQutritBound.md)
