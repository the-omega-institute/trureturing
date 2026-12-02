# The scalar Seidel transfer for C-graphs

## Abstract

Composition and zero terminal sums for the scalar C-graph Seidel transfer.

**Theorem 1.1 (Transfers along concatenated lists).**

$$\forall u : \mathbb{R}, P : List\left(\mathbb{N} \times \mathbb{N}\right), Q : List\left(\mathbb{N} \times \mathbb{N}\right), s : \mathbb{R} \times \mathbb{R}, z : \mathbb{R} \times \mathbb{R}, T\left(u, append\left(P, Q\right), s, z\right) \Leftrightarrow \exists m : \mathbb{R} \times \mathbb{R}, T\left(u, P, s, m\right) \land T\left(u, Q, m, z\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/Cographs/CographSeidelTransfer.transfer_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=23>.

*Commentary.*

Write T(μ, P, s, z) for the paired updates along the list P from state s to state z. A step (p,q) updates (w,v) to (w′,v′) by (μ−1+2p)(w−w′) = 2pv and (μ+1−2q)(v′−v) = 2qw′. The empty transfer leaves its state fixed. Induction on the first list splits the transfer at its final state and also concatenates the two transfers.

**Theorem 1.2 (Singleton transfers close arbitrarily near the endpoint).**

$$\forall \varepsilon : \mathbb{R}, 0 < \varepsilon \Rightarrow \exists k : \mathbb{N}, 2 \leq k \land (\exists x : \mathbb{R}, \sqrt{2} < x \land x < \sqrt{2} + \varepsilon \land x \in E\left(k\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/Cographs/CographSeidelTransfer.singleton_near_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. URL: <https://arxiv.org/pdf/2611.06981v1#page=23>.

*Commentary.*

E(k) is the set of parameters for which k copies of (1,1) send (1,1) to a state with zero coordinate sum.

For k ≥ 2, choose μ = √(1 + cos(π/(2k−1))⁻²). The singleton update has trace 2−4/(μ²−1) = 2 cos θ with θ = π−2π/(2k−1). The starting sum and first sum are both 2. The cosine recurrence gives the sum at step j as 2 cos((j−1/2)θ)/cos(θ/2), which vanishes at j = k. The chosen parameters are strictly above √2 and converge to it.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/CographSeidelTransfer.singleton_near_edge`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/CographSeidelTransfer.transfer_append`
