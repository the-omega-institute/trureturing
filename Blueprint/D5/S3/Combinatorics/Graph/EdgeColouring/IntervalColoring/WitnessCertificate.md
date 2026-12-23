# Checking and interpreting colored edge lists

## Abstract

A Boolean certificate checker constructs an interval coloring with a specified edge count.

**Definition 1.1 (A colored endpoint triple).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.WitnessEdge`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.WitnessEdge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The endpoints and the color are natural numbers.

**Definition 1.2 (The Boolean checker).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.certificateAccepted`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.certificateAccepted` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Check strictly ordered bounded endpoints, palette bounds, distinct endpoint pairs, use of every color, a permutation of the incident colors with the interval determined by each start and list length, and the specified list count.

**Definition 1.3 (The semantic certificate).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.Certificate`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.Certificate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The fields record endpoint and palette bounds, distinct endpoint pairs, color coverage, properness, exact vertex spectra at every natural color and list length.

**Theorem 1.4 (Soundness for all lists and starts).**

$$\forall n \in Nat,\; \forall s \in Nat,\; \forall count \in Nat,\; \forall data \in \mathrm{List}\left(WitnessEdge\right),\; \forall starts \in \mathrm{List}\left(Nat\right),\; (\mathrm{certificateAccepted}\left(n, s, count, data, starts\right) = true) \Rightarrow (\mathrm{Certificate}\left(n, s, count, data, starts\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.certificate_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Checking all vertices and colors in the finite ranges gives coverage and every incident-list permutation. The target interval is duplicate-free and has exactly the colors specified by its endpoints.

**Definition 1.5 (The typed coloring and its edge count).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.toColoring`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.toColoring` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The endpoint bounds put each raw pair in Fin n × Fin n. Distinct endpoint pairs make this map injective on the certified list. The corresponding finite set has the checked size, and its color map transports properness and the vertex spectra.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.Certificate`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.WitnessEdge`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.certificateAccepted`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.certificate_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/WitnessCertificate.toColoring`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Coloring](Coloring.md)
