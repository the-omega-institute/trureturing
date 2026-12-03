# The four-eigenvalue obstruction to Grover transfer

## Abstract

The exact four-eigenvalue spectrum excludes perfect Grover transfer between distinct vertex-type states.

**Definition 1.1 (Vertex-type states on arcs).**

$$\operatorname{vertexTypeState}\left(G, x\right) = \operatorname{mulVec}\left(\operatorname{conjTranspose}\left(d\right), \operatorname{basisVector}\left(x\right)\right)$$

*Formalization.* `D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.vertexTypeState` (`✓ std3`).

*Citation.* Sho Kubota; Hiroto Sekido; Harunobu Yata; Kiyoto Yoshino (2026). *Strongly regular and strongly walk-regular graphs that admit perfect state transfer*. DOI: [10.48550/arXiv.2506.02530](https://doi.org/10.48550/arXiv.2506.02530). URL: <https://arxiv.org/abs/2506.02530v2>.

*Commentary.*

Each arc is a dart with an origin and a terminus. The vertex-by-arc matrix d has entry inverse square root of the terminus degree at its terminus and zero elsewhere. The vertex-type state is the corresponding column of the adjoint. On positive-degree regular graphs d times its adjoint is the identity, since each vertex has k incoming darts and different terminal fibers are disjoint.

**Definition 1.2 (Question 6.4).**

$$claim \Leftrightarrow (\exists V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \exists G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \exists k \in \mathbb{N},\; \operatorname{Connected}\left(G\right) \land \left(\operatorname{IsRegularOfDegree}\left(G, k\right) \land \left(\operatorname{spectrum}\left(\mathbb{R}, \operatorname{adjMatrix}\left(G, \mathbb{C}\right)\right) = \{k,\frac{k}{2},0,-\frac{k}{2}\} \land \left(\exists x \in V,\; \exists y \in V,\; \exists t \in \mathbb{N},\; \exists gamma \in \mathbb{C},\; x \ne y \land \left(0<t \land \left(\operatorname{norm}\left(gamma\right) = 1 \land \operatorname{mulVec}\left((\operatorname{grover}\left(G\right))^{t}, \operatorname{vertexTypeState}\left(G, x\right)\right) = \operatorname{smul}\left(gamma, \operatorname{vertexTypeState}\left(G, y\right)\right)\right)\right)\right)\right)\right))$$

*Formalization.* `D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.claim` (`✓ std3`).

*Citation.* Sho Kubota; Hiroto Sekido; Harunobu Yata; Kiyoto Yoshino (2026). *Strongly regular and strongly walk-regular graphs that admit perfect state transfer*. DOI: [10.48550/arXiv.2506.02530](https://doi.org/10.48550/arXiv.2506.02530). URL: <https://arxiv.org/abs/2506.02530v2>.

*Commentary.*

Kubota, Sekido, Yata and Yoshino ask whether a connected k-regular graph with eigenvalues {k, ±k/2, 0} admits perfect state transfer. The graph is finite and simple. The spectrum is the exact set of distinct adjacency eigenvalues. The two vertices are distinct, the time is a positive integer, and the complex transfer phase has norm one. The transfer equation uses the original Grover matrix acting on darts.

**Theorem 1.3 (No transfer in the four-eigenvalue class).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.result` (`✓ std3`). ∎

*Resolves.* `Problems/kubota-sekido-yata-yoshino-2026-grover-four-eigenvalue-transfer` (refuted) by `D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kubota-sekido-yata-yoshino-2026-grover-four-eigenvalue-transfer","declaration_gid":"D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sho Kubota; Hiroto Sekido; Harunobu Yata; Kiyoto Yoshino (2026). *Strongly regular and strongly walk-regular graphs that admit perfect state transfer*. DOI: [10.48550/arXiv.2506.02530](https://doi.org/10.48550/arXiv.2506.02530). URL: <https://arxiv.org/abs/2506.02530v2>.

*Commentary.*

For the Grover matrix U and arc reversal R, the entry formula gives U = R(2d*d − I). The identities dd* = I and dRd* = A/k imply that dU^t d* is the first-kind Chebyshev polynomial of A/k. The constant eigenspace forces phase one. Its projector is J/n by connectedness. The four spectral projectors have constant diagonal and each is nonzero, so transfer forces each Chebyshev value to have absolute value one.

The scalar periods for the four eigenvalues are 1, 6, 4, and 3. The common unit-magnitude residues are 0 and 6 modulo 12. The zero residue returns the vertex to itself. At residue 6 the compressed matrix is I − 2E_0, where E_0 projects onto the zero eigenspace. Transfer to a distinct vertex forces E_0[x,x] = 1/2. The projector formula gives n(8 − k) = 6k.

The cubic spectral identity counts twice the number q of edges in the graph induced by the neighbors of x, so 8nq = 3k^3. The two equations give 16q = k^2(8 − k). For 0 < k < 8 only k = 4 satisfies this divisibility condition, and then n = 6. The projector for the eigenvalue k/2 has zero diagonal at that pair. Orthogonality forces it to vanish, contradicting the exact spectrum.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.claim`
- Truth anchor: `D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.result`
- Truth anchor: `D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.vertexTypeState`
- Dependency: [D5/S3/Quantum/Dynamics/CubicGroverTwiceOddPeriod](CubicGroverTwiceOddPeriod.md)
