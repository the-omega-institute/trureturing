# Uniform average mixing at odd prime-power path moduli

## Abstract

Every odd prime-power path modulus of exponent at least two admits a finite positive law with uniform average mixing.

**Theorem 1.1 (A finite positive uniform mixing law).**

$$\sum_{1 \leq j \leq k} w_{j} \cdot M\left(t_{j}, u, v\right) = \frac{1}{N}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.result` (`✓ std3`). ∎

*Resolves.* `Problems/viren-2026-odd-prime-power-path-mixing` (proved) by `D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"viren-2026-odd-prime-power-path-mixing","declaration_gid":"D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

Let p be an odd prime and a an integer at least three. Put q = p to the power a, N = q minus one, and m = N/2. For the native path on N vertices, let A be its adjacency matrix and let M(t,u,v) be the squared modulus of the (u,v) entry of exp(i t A). There exist k distinct positive real times and k strictly positive real weights of total mass one, with 1 ≤ k ≤ m squared plus one, satisfying the displayed identity simultaneously for every u and v.

The finite stretched phase law supplies complex unit coordinates with product one on each nonzero folded residue block. Taken as circle coordinates, these points lie on the folded phase torus. Taking real parts of their weighted pair moments gives stretched difference moments −λ/N above the diagonal, with stretch factor λ > 1, and zero sum moments on and below the diagonal.

Positive orbit transfer realizes the unscaled difference moments −1/N above the diagonal and the same zero sum moments on and below the diagonal at actual positive times with the stated support bound. Cosine evenness supplies the reversed differences, mass one supplies the repeated-index differences, and symmetry supplies the remaining sums. Since q = N + 1 and N is even, the path-projector identity yields the entrywise average J/N.

These moduli form an unbounded family outside the powers of two, primes and twice primes in Kang's criterion. This answers the infinite-family question in Section 7 of Viren's paper.

**Theorem 1.2 (Uniform average mixing at odd prime squares).**

$$\forall p, N \in \mathbb{N}, (Prime\left(p\right) \land Odd\left(p\right) \land N = p^{2} - 1) \Rightarrow \exists k \in \mathbb{N}, \exists t, w \in \mathbb{R}^{Fin\left(k\right)}, (1 \leq k \leq (\frac{N}{2})^{2} + 1 \land Injective\left(t\right) \land (\forall j \in Fin\left(k\right), (0 < t\left(j\right) \land 0 < w\left(j\right))) \land \sum_{j \in Fin\left(k\right)} w\left(j\right) = 1 \land (\forall u, v \in Fin\left(N\right), \sum_{j \in Fin\left(k\right)} w\left(j\right) \cdot M\left(t\left(j\right), u, v\right) = \frac{1}{N}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.prime_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

The same native mixing matrix M is used on the path with N = p² − 1 vertices. One collection of times and weights works simultaneously for every vertex pair, so its matrix average is J/N.

The square phase law uses the negatives of a permuted copy of the block phases for the singleton coordinates. The resulting phase law has block product one, zero nonconjugate moments, and conjugate moments −λ/N off the diagonal for λ = 1 + 1/(2p).

Positive orbit transfer with exponent parameter one gives a positive time law. Real parts of the phase moments supply the upper-triangular difference target and the lower-triangular and diagonal sum target. Cosine evenness and symmetry recover the complementary entries, while mass one supplies the diagonal difference moments. The native path-projector identity gives the displayed average.

This establishes the existence assertion in Viren’s Conjecture 1.5 for moduli q = p² with p an odd prime.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.prime_square`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.result`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer](PositiveOrbitTransfer.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/ProjectorMixing](ProjectorMixing.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw](StretchedPhaseLaw.md)
