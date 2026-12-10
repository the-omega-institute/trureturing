# Exact period and transfer times for the six-point grid

## Abstract

The frozen nonabelian Cayley graph gives phase-one transfers precisely on the sixths of its least period.

**Definition 1.1 (Six-grid return period).**

Lean statement: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.period`

*Formalization.* `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.period` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Use the real number π/√3.

Use the finite group G, unweighted connections C and order-six shift g from Witness. The graph with arcs x → xs for s ∈ C is oriented and its underlying graph is connected. Let A be its signed row-source adjacency, H = iA, U(t) = exp(−itH), and τ = π/(6√3). The frozen result gives U(τ) as the row shift for g. The first ternary coordinate gives a character with signed multiplicities (0,4,−4) and eigenvalue 4i√3 for A. At transfer each character phase is a cube root, forcing integer multiples of τ.

**Theorem 1.2 (Exact transfers in Song’s convention).**

$$U(t)e_u=\gamma e_v \iff \exists n\in\mathbb{Z}, t=n\tau \land v=ug^{-n} \land \gamma=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.forward_transfer_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

The equivalence applies to every real t, source u and destination v in G, and complex phase γ. Powers of the row shift act on columns by the inverse displacement.

**Theorem 1.3 (Exact transfers for the opposite sign).**

$$U(-t)e_u=\gamma e_v \iff \exists n\in\mathbb{Z}, t=n\tau \land v=ug^{n} \land \gamma=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.inverse_transfer_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

The equivalence applies to every real t, all u,v in G and every complex γ. The propagator is exp(itH) = U(−t).

**Theorem 1.4 (Least positive global return).**

$$T=6\tau=\frac{\pi}{\sqrt{3}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.least_global_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

T is the least real t > 0 with exp(tA) equal to the identity. The order-six shift returns exactly at indices divisible by six.

**Theorem 1.5 (Realization from every vertex).**

$$\Lambda=\frac{1}{6}\mathbb{Z}/\mathbb{Z}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.connected_oriented_cayley_six_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

At every vertex u, the connected graph with oriented connections C has distinct supported Hermitian eigenvalues zero and −4√3. Its least positive Song return at u is T = π/√3. The displayed Λ equals the residues t/T of all times t that transfer from u to some vertex.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.connected_oriented_cayley_six_grid`
- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.forward_transfer_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.inverse_transfer_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.least_global_period`
- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.period`
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongQuestion4](SongQuestion4.md)
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness](Witness.md)
