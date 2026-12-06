# Checking the 92-edge witness

## Abstract

The checker certifies a proposed list of ordered pairs colored with all 23 colors.

**Definition 1.1 (A raw edge triple).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.Edge`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.Edge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The three natural-number fields give the first endpoint, the second endpoint and the color.

**Definition 1.2 (The concrete witness triples).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.edges`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.edges` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The list consists of 92 triples. The values agree with the certificate whose CSV has SHA-256 8e2b5e66180933839574f51cb997f9678264c2b9dad3cbe7555ef5a33cc004fe.

**Definition 1.3 (Raw incident colors).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.incidentColors`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.incidentColors` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Filter the list by equality of either endpoint to the vertex and map the retained triples to their colors.

**Definition 1.4 (First colors of the witness spectra).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.lowerEndpoint`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.lowerEndpoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

In vertex order 0 through 14 the first colors are 1, 1, 2, 2, 4, 4, 5, 5, 7, 7, 9, 9, 10, 10, 21.

**Definition 1.5 (The Boolean checker).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

For the supplied triples and interval starts, check the ordered endpoint and palette bounds, absence of duplicate endpoint pairs, all 23 colors, permutation of each incident color list with its consecutive interval, and length 92.

**Definition 1.6 (The meaning of acceptance).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.Certificate`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.Certificate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The fields give endpoint and palette bounds, unique endpoint pairs, palette coverage, distinct incident colors, an exact interval spectrum at each of the fifteen vertices, and list length 92.

**Theorem 1.7 (Soundness for supplied lists).**

$$\forall data \in \mathrm{List}\left(Edge\right),\; \forall starts \in \mathrm{List}\left(\mathrm{Nat}\right),\; (\mathrm{certificateAccepted}\left(data, starts\right) = true) \Rightarrow (\mathrm{Certificate}\left(data\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificate_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

The lists of vertices and colors exhaust their respective finite ranges. Permutation against the corresponding range list proves both properness and exact interval membership.

**Theorem 1.8 (Acceptance of the concrete edge list).**

$$\mathrm{certificateAccepted}\left(edges, lowerEndpoint\right) = true$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Kernel reduction checks the supplied witness against the Boolean specification.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.Certificate`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.Edge`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificateAccepted_edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.certificate_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.incidentColors`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Witness15.lowerEndpoint`
