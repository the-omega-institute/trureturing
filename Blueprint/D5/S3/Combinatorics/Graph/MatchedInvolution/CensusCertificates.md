# Soundness of the census certificate

## Abstract

Three orbit extension coverage proofs starting at the empty edge set and a terminal coverage proof assemble a certificate. For a feasible transposition count, the certificate covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. The relabeling to a terminal representative commutes with the involution. Terminal coverage gives a target isomorphism when the representative has no isolated vertex.

**Theorem 1.1 (Soundness of the census certificate).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.assemble`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.assemble` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Three orbit extension coverage proofs starting at the empty edge set and a terminal coverage proof assemble a certificate. For a feasible transposition count, the certificate covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. The relabeling to a terminal representative commutes with the involution. Terminal coverage gives a target isomorphism when the representative has no isolated vertex.

**Definition 1.2 (Lookup).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.lookup`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.lookup` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Look up the image of a vertex in an array with the vertex itself as the fallback.

**Definition 1.3 (Relabeling).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Relabeling`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Relabeling` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Store a proposed vertex permutation and its inverse by their arrays of images.

**Definition 1.4 (Check).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.check`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.check` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Check the inverse identities for a proposed relabeling.

**Definition 1.5 (Step row).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.StepRow`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.StepRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An extension row gives an index and a relabeling.

**Definition 1.6 (Check extension).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkExtension`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkExtension` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Return true immediately if the unordered pair is already in the current edge set, even when the optional row is absent. Otherwise require a row with a valid next-level index, check that the proposed preimage map is a left inverse of the image map and that the image map commutes with the normalized action, and check that the relabeled extension and the selected representative have the same edge set.

**Definition 1.7 (Check extensions).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkExtensions`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkExtensions` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Check rows for all eligible orbit extensions from one representative.

**Definition 1.8 (Check step).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkStep`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkStep` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Verify the rows for each representative of one extension level.

**Theorem 1.9 (Check step sound).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkStep_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkStep_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A successful Boolean step check gives the proposition that every eligible extension is covered.

**Definition 1.10 (Graph of).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.graphOf`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.graphOf` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Make the simple graph whose edges are given by the labels.

**Definition 1.11 (From edge set image iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.fromEdgeSet_image_iso`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.fromEdgeSet_image_iso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Relabeling an edge finset by a vertex permutation gives a graph isomorphism.

**Definition 1.12 (Cast labels).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.castLabels`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.castLabels` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Transport the labels across equality of the vertex orders.

**Definition 1.13 (Cast labels iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.castLabels_iso`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.castLabels_iso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Transport across equality of orders induces an isomorphism of the labeled graphs.

**Definition 1.14 (Targets).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Targets`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Targets` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A terminal target is indexed by one of the twenty-two witnesses and supplies its vertex order and labels.

**Definition 1.15 (Check terminal).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminal`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Check an isolated vertex or an isomorphism to a proposed terminal target.

**Definition 1.16 (Check terminals).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminals`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminals` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Check the terminal row of every listed representative.

**Definition 1.17 (Terminal covers).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.TerminalCovers`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.TerminalCovers` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For each listed representative, if every vertex in its graph has a neighbor, there exists a target whose graph is isomorphic to it.

**Theorem 1.18 (Check terminals sound).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminals_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminals_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Each accepted Boolean row verifies either a specified isolated vertex or a specified isomorphism to a target. Full support rules out the isolated-vertex case, which proves TerminalCovers.

**Definition 1.19 (Certified).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Certified`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Certified` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A certificate specifies an empty initial representative, coverage for three extensions by two-edge orbits of the normalized action, and terminal coverage for the third level.

**Theorem 1.20 (Graph of adj).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.graphOf_adj`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.graphOf_adj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Adjacency between distinct vertices is equivalent to membership of their unordered pair in the label edge set.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Certified`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Relabeling`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.StepRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.Targets`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.TerminalCovers`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.assemble`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.castLabels`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.castLabels_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.check`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkExtension`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkExtensions`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkStep`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkStep_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminal`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminals`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.checkTerminals_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.fromEdgeSet_image_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.graphOf`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.graphOf_adj`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/CensusCertificates.lookup`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrbits](CensusOrbits.md)
