# Uniform average mixing at odd prime-power path moduli

## Abstract

Every odd prime-power path modulus of exponent at least three admits a finite positive law with uniform average mixing.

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

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.result`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/HigherPowerStretchedPhaseLaw](HigherPowerStretchedPhaseLaw.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer](PositiveOrbitTransfer.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/ProjectorMixing](ProjectorMixing.md)
