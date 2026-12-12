# Path sine projectors

## Abstract

The Dirichlet sine projectors resolve the identity and path reversal. The sum of their entrywise squares has an explicit formula.

Let N be the number of vertices and put q = N + 1. The modes and vertices run from 1 through N in the formulas, corresponding to Lean indices in Fin N plus one. Write E_r for the outer product of the sine mode with entries sqrt(2/q) sin(r u pi/q), I for the identity, R for the permutation with entry one exactly when u + v = q, and J for the all-ones matrix. These identities hold for every N, including even N. Viren states the source results for q ≥ 3.

**Theorem 1.1 (Resolution of the identity).**

$$\sum_{1 \leq r \leq N} E_{r} = I$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/Projectors.sum_projectors` (`✓ std3`). ∎

*Citation.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

The product of two sines is half the difference of cosines at the difference and sum of the two vertex labels. The finite cosine sums cancel for distinct labels. For equal labels the sine product sum is q/2, which cancels the projector factor 2/q. Viren uses this resolution at the start of the proof of Lemma 2.4(a).

**Theorem 1.2 (Resolution of reversal).**

$$\sum_{1 \leq r \leq N} (-1)^{r - 1} \cdot E_{r} = R$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/Projectors.sum_signed_projectors` (`✓ std3`). ∎

*Citation.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

Reversing one vertex replaces its sine argument x by r pi minus x. This multiplies the sine by the sign (-1) to the power r-1. Apply the identity resolution with one vertex reversed. The proof of Viren’s Lemma 2.4(a) gives this signed sum with the equivalent exponent r+1.

**Theorem 1.3 (Sum of the Hadamard squares).**

$$\sum_{1 \leq r \leq N} \operatorname{Hadamard}\left(E_{r}, E_{r}\right) = \frac{J + \frac{I + R}{2}}{q}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/Projectors.sum_hadamard_sq_projectors` (`✓ std3`). ∎

*Citation.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

Expanding the squared sines gives double-angle cosines. Their sum over modes is N if the corresponding integer frequency is divisible by q and minus one otherwise. For the difference of vertex labels, divisibility occurs exactly at equal vertices. For their sum, it occurs exactly at reversed vertices. The individual labels lie strictly between zero and q. This is the formula for D₀ in Viren’s Lemma 2.4(c).

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/Projectors.sum_hadamard_sq_projectors`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/Projectors.sum_projectors`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/Projectors.sum_signed_projectors`
