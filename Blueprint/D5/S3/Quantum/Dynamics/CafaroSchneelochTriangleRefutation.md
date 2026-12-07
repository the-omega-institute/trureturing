# Volume complexity on three successive rays

## Abstract

A single C¹ qubit evolution violates the Cafaro–Schneeloch volume-complexity triangle inequality.

**Definition 1.1 (Triangle inequality on a regular chart).**

$$\forall p \in \operatorname{QubitStatePath},\; \forall h \in \operatorname{QubitMatrixPath},\; \forall theta \in \operatorname{RealPath},\; \forall phi \in \operatorname{RealPath},\; \operatorname{ChartEvolution}\left(p, h, theta, phi\right) \Rightarrow \left(\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; \forall c \in \mathbb{R},\; a < b \Rightarrow \left(b < c \Rightarrow \left(\operatorname{DistinctRays}\left(\operatorname{at}\left(p, a\right), \operatorname{at}\left(p, b\right)\right) \Rightarrow \left(\operatorname{DistinctRays}\left(\operatorname{at}\left(p, b\right), \operatorname{at}\left(p, c\right)\right) \Rightarrow \left(\operatorname{DistinctRays}\left(\operatorname{at}\left(p, a\right), \operatorname{at}\left(p, c\right)\right) \Rightarrow \left(\operatorname{SegmentAdmissible}\left(theta, phi, a, b\right) \Rightarrow \left(\operatorname{SegmentAdmissible}\left(theta, phi, b, c\right) \Rightarrow \left(\operatorname{SegmentAdmissible}\left(theta, phi, a, c\right) \Rightarrow \operatorname{volumeComplexity}\left(theta, phi, a, c\right) \le \operatorname{volumeComplexity}\left(theta, phi, a, b\right) + \operatorname{volumeComplexity}\left(theta, phi, b, c\right)\right)\right)\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.claim` (`✓ std3`).

*Citation.* Carlo Cafaro; James Schneeloch (2026). *Invariance Properties of an Information Geometry-Based Complexity Measure in Qubit Dynamics*. DOI: [10.48550/arXiv.2612.02111](https://doi.org/10.48550/arXiv.2612.02111). URL: <https://arxiv.org/abs/2612.02111v1>.

*Commentary.*

For every normalized C¹ state on the real time line and one continuous Hamiltonian, the chart evolution requires Hermiticity, the Schrödinger equation with ℏ=1, the equation (3) readouts θ=2 arctan(|ψ₁|/|ψ₀|) and φ=arg ψ₁−arg ψ₀, and 0<θ<π, 0≤φ<2π, all at every time. Each pair of endpoint rays is distinct up to unit complex phase. Each closed segment requires both angle images to have more than one point and its normalizer to be positive. The area uses the integral of √(sin²θ/16). The access rectangle uses the two coordinates at the segment start and at the current time. Its time integral is divided by the segment duration. The normalizer uses separate attained angle extrema. Complexity is the difference between the normalizer and the mean area divided by the normalizer. These are equations (1), (3), (6)–(9) and (11)–(13).

**Theorem 1.2 (Exact mean area, normalizer and complexity).**

$$\forall i \in \operatorname{Fin}\left(3\right),\; \operatorname{segmentFigures}\left(i\right) = \operatorname{expectedFigures}\left(i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.exactFigures` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carlo Cafaro; James Schneeloch (2026). *Invariance Properties of an Information Geometry-Based Complexity Measure in Qubit Dynamics*. DOI: [10.48550/arXiv.2612.02111](https://doi.org/10.48550/arXiv.2612.02111). URL: <https://arxiv.org/abs/2612.02111v1>.

*Commentary.*

The equality is over all three segment indices. For [0,1], [1,2] and [0,2], the ordered triples of mean area, normalizer and complexity are (59/280, 1/4, 11/70), (59/1120, 1/16, 11/70), (33/224, 1/4, 23/56). The volume integration reduces to the integral of (q(t)−q(a))²/4 on each segment with start a.

**Theorem 1.3 (The fixed Hamiltonian trajectory).**

$$\operatorname{ContDiffOne}\left(U\right) \land \left(\left(\forall t \in \mathbb{R},\; \operatorname{TwoSidedUnitary}\left(\operatorname{at}\left(U, t\right)\right)\right) \land \left(\operatorname{ChartEvolution}\left(\operatorname{psi}, H, \operatorname{theta}, \operatorname{phi}\right) \land \left(\left(\forall t \in \mathbb{R},\; \operatorname{at}\left(\operatorname{psi}, t\right) = \operatorname{BlochRepresentative}\left(\operatorname{at}\left(\operatorname{theta}, t\right), \operatorname{at}\left(\operatorname{phi}, t\right)\right)\right) \land \left(\operatorname{DistinctRays}\left(\operatorname{at}\left(\operatorname{psi}, 0\right), \operatorname{at}\left(\operatorname{psi}, 1\right)\right) \land \left(\operatorname{DistinctRays}\left(\operatorname{at}\left(\operatorname{psi}, 1\right), \operatorname{at}\left(\operatorname{psi}, 2\right)\right) \land \left(\operatorname{DistinctRays}\left(\operatorname{at}\left(\operatorname{psi}, 0\right), \operatorname{at}\left(\operatorname{psi}, 2\right)\right) \land \left(\operatorname{SegmentAdmissible}\left(\operatorname{theta}, \operatorname{phi}, 0, 1\right) \land \left(\operatorname{SegmentAdmissible}\left(\operatorname{theta}, \operatorname{phi}, 1, 2\right) \land \left(\operatorname{SegmentAdmissible}\left(\operatorname{theta}, \operatorname{phi}, 0, 2\right) \land \left(\operatorname{image}\left(\operatorname{theta}, \operatorname{Icc}\left(0, 1\right)\right) = \operatorname{Icc}\left(\frac{\operatorname{pi}}{3}, \frac{2 \operatorname{pi}}{3}\right) \land \left(\operatorname{image}\left(\operatorname{theta}, \operatorname{Icc}\left(1, 2\right)\right) = \operatorname{Icc}\left(\frac{\operatorname{pi}}{2}, \frac{2 \operatorname{pi}}{3}\right) \land \left(\operatorname{image}\left(\operatorname{theta}, \operatorname{Icc}\left(0, 2\right)\right) = \operatorname{Icc}\left(\frac{\operatorname{pi}}{3}, \frac{2 \operatorname{pi}}{3}\right) \land \left(\operatorname{image}\left(\operatorname{phi}, \operatorname{Icc}\left(0, 1\right)\right) = \operatorname{Icc}\left(0, 1\right) \land \left(\operatorname{image}\left(\operatorname{phi}, \operatorname{Icc}\left(1, 2\right)\right) = \operatorname{Icc}\left(\frac{1}{2}, 1\right) \land \left(\operatorname{image}\left(\operatorname{phi}, \operatorname{Icc}\left(0, 2\right)\right) = \operatorname{Icc}\left(0, 1\right) \land \left(\operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 0, 1\right) = \frac{11}{70} \land \left(\operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 1, 2\right) = \frac{11}{70} \land \left(\operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 0, 2\right) = \frac{23}{56} \land \left(\operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 0, 2\right) - (\operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 0, 1\right) + \operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 1, 2\right)) = \frac{27}{280} \land \left(\neg (\operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 0, 2\right) \le \operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 0, 1\right) + \operatorname{volumeComplexity}\left(\operatorname{theta}, \operatorname{phi}, 1, 2\right))\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carlo Cafaro; James Schneeloch (2026). *Invariance Properties of an Information Geometry-Based Complexity Measure in Qubit Dynamics*. DOI: [10.48550/arXiv.2612.02111](https://doi.org/10.48550/arXiv.2612.02111). URL: <https://arxiv.org/abs/2612.02111v1>.

*Commentary.*

Let S be 3u²−2u³ after clamping u to [0,1], q(t)=S(4t)−S(4(t−1))/2, θ(t)=arccos(1/2−q(t)) and φ(t)=q(t). The matrix U has rows (cos(θ/2),−sin(θ/2)) and (exp(iφ)sin(θ/2),exp(iφ)cos(θ/2)). It is C¹ and unitary on both sides at every time. The state ψ is its first column and H=iU′Uᴴ gives chart evolution on the whole real line. The three distinct rays are evaluated at 0, 1 and 2. The polar images are [π/3,2π/3], [π/2,2π/3] and [π/3,2π/3]. The azimuthal images are [0,1], [1/2,1] and [0,1]. Every lower endpoint is strictly below the corresponding upper endpoint. The positive normalizers and exact complexities follow from the area computations. The reverse gap is 27/280.

**Theorem 1.4 (Refutation of the universal inequality).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/cafaro-schneeloch-2026-volume-complexity-triangle` (refuted) by `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cafaro-schneeloch-2026-volume-complexity-triangle","declaration_gid":"D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Carlo Cafaro; James Schneeloch (2026). *Invariance Properties of an Information Geometry-Based Complexity Measure in Qubit Dynamics*. DOI: [10.48550/arXiv.2612.02111](https://doi.org/10.48550/arXiv.2612.02111). URL: <https://arxiv.org/abs/2612.02111v1>.

*Commentary.*

The fixed evolution and the ordered times 0, 1 and 2 satisfy every premise of the claim. Its full-segment complexity exceeds the two subsegment complexities added together. The reference is §V.2.2 after equation (115). The sufficient-conditions question remains.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.claim`
- Truth anchor: `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.counterexample`
- Truth anchor: `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.exactFigures`
- Truth anchor: `D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.result`
- Dependency: [D5/S3/Quantum/FiniteDimensional](../FiniteDimensional.md)
