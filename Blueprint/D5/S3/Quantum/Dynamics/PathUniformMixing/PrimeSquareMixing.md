# Uniform average mixing at odd prime squares

## Abstract

Every odd prime-square path modulus admits a finite positive law with uniform average mixing.

**Theorem 1.1 (Uniform average mixing at odd prime squares).**

$$\forall p, N \in \mathbb{N}, (Prime\left(p\right) \land Odd\left(p\right) \land N = p^{2} - 1) \Rightarrow \exists k \in \mathbb{N}, \exists t, w \in \mathbb{R}^{Fin\left(k\right)}, (1 \leq k \leq (\frac{N}{2})^{2} + 1 \land Injective\left(t\right) \land (\forall j \in Fin\left(k\right), (0 < t\left(j\right) \land 0 < w\left(j\right))) \land \sum_{j \in Fin\left(k\right)} w\left(j\right) = 1 \land (\forall u, v \in Fin\left(N\right), \sum_{j \in Fin\left(k\right)} w\left(j\right) \cdot M\left(t\left(j\right), u, v\right) = \frac{1}{N}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/PrimeSquareMixing.prime_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

On the path with N = p² − 1 vertices and adjacency matrix A, M(t,u,v) is the squared modulus of the (u,v) entry of exp(i t A). One collection of times and weights works simultaneously for every vertex pair, so its matrix average is J/N.

The square phase law uses the negatives of a permuted copy of the block phases for the singleton coordinates. The resulting phase law has block product one, zero nonconjugate moments, and conjugate moments −λ/N off the diagonal for λ = 1 + 1/(2p).

The block products put the unit-circle phase samples in the folded phase torus for q = p² and block modulus p. The closure theorem at exponent parameter e = 1 identifies this torus with the closure of the strictly positive time orbit. The shared positive-time transfer then uses that closure membership and the stretched phase moments to obtain the law. Real parts of the phase moments supply the upper-triangular difference target and the lower-triangular and diagonal sum target. Cosine evenness and symmetry recover the complementary entries, while mass one supplies the diagonal difference moments. The native path-projector identity gives the displayed average.

This establishes the existence assertion in Viren’s Conjecture 1.5 for moduli q = p² with p an odd prime.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PrimeSquareMixing.prime_square`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedOrbitMixing](StretchedOrbitMixing.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw](StretchedPhaseLaw.md)
