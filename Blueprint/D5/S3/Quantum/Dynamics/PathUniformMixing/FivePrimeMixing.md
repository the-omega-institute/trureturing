# Uniform average mixing at five times a prime

## Abstract

Every prime p at least thirteen gives a finite positive uniform mixing law at path modulus 5p.

**Theorem 1.1 (Uniform average mixing at five times a prime).**

$$\forall p, N \in \mathbb{N}, (Prime\left(p\right) \land 13 \leq p \land N = 5 \cdot p - 1) \Rightarrow \exists k \in \mathbb{N}, \exists t, w \in \mathbb{R}^{Fin\left(k\right)}, (1 \leq k \leq (\frac{N}{2})^{2} + 1 \land Injective\left(t\right) \land (\forall j \in Fin\left(k\right), (0 < t\left(j\right) \land 0 < w\left(j\right))) \land \sum_{j \in Fin\left(k\right)} w\left(j\right) = 1 \land (\forall u, v \in Fin\left(N\right), \sum_{j \in Fin\left(k\right)} w\left(j\right) \cdot M\left(t\left(j\right), u, v\right) = \frac{1}{N}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeMixing.five_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

On the path with N = 5p − 1 vertices and native adjacency matrix A, M(t,u,v) is the squared modulus of the (u,v) entry of exp(i t A). The same times and weights work for all vertex pairs, giving the matrix average J/N.

The phase slots map to the native folded indices through the private row and column pivots and the two-element CRT intersection fibers. This bijection identifies the image of each row or column embedding with the corresponding folded residue block.

The finite phase law has product one on these blocks, zero sum moments, and off-diagonal conjugate moments −λ/N with λ > 36/31. Every integer vector with zero frequency dot product defines a character that is identically one on the time orbit. Each such vector is an integer linear combination of the row and column incidences, so the block products give character value one on every transported phase sample. This places every sample in the closure of the strictly positive time orbit.

The shared convex transfer realizes the target moments at distinct positive times. Real parts provide the stored difference and sum moments, cosine symmetry recovers the other entries, and the projector criterion gives uniform mixing.

This establishes the existence assertion for moduli q = 5p with p prime and p ≥ 13. [Viren’s Conjecture 1.5](https://arxiv.org/html/2612.12347v1#S1.Thmtheorem5)

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeMixing.five_prime`
- Dependency: [D5/S3/Fourier/WeightedPhaseRelationLattice](../../../Fourier/WeightedPhaseRelationLattice.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseLaw](FivePrimePhaseLaw.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeRelations](FivePrimeRelations.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedOrbitMixing](StretchedOrbitMixing.md)
