# Third-order realignment and positive partial transpose

## Abstract

A dimension-four PPT state violates the third-order realignment bound.

**Definition 1.1 (Singular moments).**

$$\forall d : \mathbb{N}, (\forall rho : \operatorname{Matrix}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \mathbb{C}\right), (\forall n : \mathbb{N}, (\operatorname{singularMoment}\left(rho, n\right) = \sum_{i : \operatorname{Fin}\left(\operatorname{card}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right)\right)\right)} (\operatorname{singularVector}\left(\operatorname{realign}\left(rho\right), i\right))^{n})))$$

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.singularMoment` (`✓ std3`).

*Citation.* Serge Deside, Vojtěch Kala, Nicolas J. Cerf (2026). *Entanglement detection from moments of the realigned state: application to continuous-variable quantum systems*. DOI: [10.48550/arXiv.2611.17021](https://doi.org/10.48550/arXiv.2611.17021). URL: <https://arxiv.org/pdf/2611.17021v1#page=11>.

*Commentary.*

The index ranges over all row singular values of the native realignment, with multiplicities and zeros included. This is the source's r_n.

**Definition 1.2 (Weak moments).**

$$\forall d : \mathbb{N}, (\forall rho : \operatorname{Matrix}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \mathbb{C}\right), (\forall n : \mathbb{N}, (\operatorname{weakMoment}\left(rho, n\right) = \operatorname{re}\left(\operatorname{trace}\left((\operatorname{realign}\left(rho\right))^{n}\right)\right))))$$

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.weakMoment` (`✓ std3`).

*Citation.* Serge Deside, Vojtěch Kala, Nicolas J. Cerf (2026). *Entanglement detection from moments of the realigned state: application to continuous-variable quantum systems*. DOI: [10.48550/arXiv.2611.17021](https://doi.org/10.48550/arXiv.2611.17021). URL: <https://arxiv.org/pdf/2611.17021v1#page=11>.

*Commentary.*

Take the real part after tracing the actual matrix power of the native realignment. Appendix A proves the trace is real for a density matrix. This is the source's w_n.

**Definition 1.3 (The expression in (D17)).**

$$\forall d : \mathbb{N}, (\forall rho : \operatorname{Matrix}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \mathbb{C}\right), (\operatorname{criterion}\left(rho\right) = 3 \cdot \operatorname{singularMoment}\left(rho, 1\right) \cdot \operatorname{singularMoment}\left(rho, 2\right) - 2 \cdot \operatorname{singularMoment}\left(rho, 3\right) + \left|(\operatorname{weakMoment}\left(rho, 1\right))^{3} - 3 \cdot \operatorname{weakMoment}\left(rho, 1\right) \cdot \operatorname{weakMoment}\left(rho, 2\right) + 2 \cdot \operatorname{weakMoment}\left(rho, 3\right)\right|))$$

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.criterion` (`✓ std3`).

*Citation.* Serge Deside, Vojtěch Kala, Nicolas J. Cerf (2026). *Entanglement detection from moments of the realigned state: application to continuous-variable quantum systems*. DOI: [10.48550/arXiv.2611.17021](https://doi.org/10.48550/arXiv.2611.17021). URL: <https://arxiv.org/pdf/2611.17021v1#page=11>.

*Commentary.*

The absolute value acts on the weak cubic polynomial. A value above one violates the separability test of Appendix D, equation (D17).

**Definition 1.4 (The universal PPT implication).**

$$\forall d : \mathbb{N}, ((0 < d) \Rightarrow (\forall rho : \operatorname{Matrix}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \mathbb{C}\right), ((\operatorname{PosSemidef}\left(rho\right)) \Rightarrow ((\operatorname{trace}\left(rho\right) = 1) \Rightarrow ((\operatorname{PosSemidef}\left(\operatorname{partialTranspose}\left(rho\right)\right)) \Rightarrow (\operatorname{criterion}\left(rho\right) \le 1))))))$$

*Formalization.* `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.claim` (`✓ std3`).

*Citation.* Serge Deside, Vojtěch Kala, Nicolas J. Cerf (2026). *Entanglement detection from moments of the realigned state: application to continuous-variable quantum systems*. DOI: [10.48550/arXiv.2611.17021](https://doi.org/10.48550/arXiv.2611.17021). URL: <https://arxiv.org/pdf/2611.17021v1#page=11>.

*Commentary.*

Section VI asks whether higher-order realignment can outperform PPT. The displayed proposition is the universal bound for (D17) in equal positive finite local dimensions. The two positivity conditions use complex matrix positive semidefiniteness and the repository's second-factor partial transpose.

**Theorem 1.5 (A dimension-four PPT separation).**

$$\neg (\forall d : \mathbb{N}, ((0 < d) \Rightarrow (\forall rho : \operatorname{Matrix}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \operatorname{Prod}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right)\right), \mathbb{C}\right), ((\operatorname{PosSemidef}\left(rho\right)) \Rightarrow ((\operatorname{trace}\left(rho\right) = 1) \Rightarrow ((\operatorname{PosSemidef}\left(\operatorname{partialTranspose}\left(rho\right)\right)) \Rightarrow (\operatorname{criterion}\left(rho\right) \le 1)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.result` (`✓ std3`). ∎

*Resolves.* `Problems/deside-kala-cerf-2026-ppt-third-moment` (refuted) by `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"deside-kala-cerf-2026-ppt-third-moment","declaration_gid":"D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serge Deside, Vojtěch Kala, Nicolas J. Cerf (2026). *Entanglement detection from moments of the realigned state: application to continuous-variable quantum systems*. DOI: [10.48550/arXiv.2611.17021](https://doi.org/10.48550/arXiv.2611.17021). URL: <https://arxiv.org/pdf/2611.17021v1#page=11>.

*Commentary.*

On each local basis {0,1,2,3}, let v be the sum of |11⟩, |22⟩ and |33⟩. Use 189 times the projector on |00⟩, twice the outer product of v with itself, and diagonal weights 4 and 1 on the directed three-cycle and its reverse. Divide the sum by 210. The two rational rectangular Gram factors supply positivity of the state and of its partial transpose.

Realignment has scalar sectors 189, 2 with multiplicity six, and 0 with multiplicity six, before division by 210. The remaining three-dimensional row Gram sector is 7 I + 14 J with J the all-ones matrix. Its orthogonal eigenbasis gives singular-value numerators 7 and √7 twice. The actual trace moments and the singular moments give (4496987 + 107410√7) / 4630500, which exceeds one.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.claim`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.criterion`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.result`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.singularMoment`
- Truth anchor: `D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.weakMoment`
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/Bipartite](../AbsolutePPT/Bipartite.md)
- Dependency: [D5/S3/Quantum/Entanglement/Witness/RealignmentSchurBound](RealignmentSchurBound.md)
- Dependency: [D5/S3/Quantum/Information/PartialTraceMutualInformation](../../Information/PartialTraceMutualInformation.md)
