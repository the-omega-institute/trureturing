# Shelling supported four-sets by vertex splits

## Abstract

If the family of supported four-sets in a maximum-label block of the five-deletion ladder complex is nonempty and admits a finite tree of good vertex splits, then its complex has a pure shelling of rank four.

**Definition 1.1 (Good vertex splits).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.GoodVertexSplits`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.GoodVertexSplits` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anshu Agarwal; Biplab Basak; Utkarsh Dubey; Debolina Ghosh (2026). *The k-cut complexes of circular and Möbius ladders*. DOI: [10.48550/arXiv.2612.16996](https://doi.org/10.48550/arXiv.2612.16996). URL: <https://arxiv.org/abs/2612.16996v1>.

*Commentary.*

A leaf has at most one facet. At a split at v, every facet A containing v has a facet B in the same family that avoids v and contains A ∖ {v}. Both subfamilies must in turn admit good vertex splits, retaining each facet in full.

**Definition 1.2 (Supported four-sets).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSets`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSets` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anshu Agarwal; Biplab Basak; Utkarsh Dubey; Debolina Ghosh (2026). *The k-cut complexes of circular and Möbius ladders*. DOI: [10.48550/arXiv.2612.16996](https://doi.org/10.48550/arXiv.2612.16996). URL: <https://arxiv.org/abs/2612.16996v1>.

*Commentary.*

Label each physical vertex by twice its column plus its row, with rows 0 and 1. Fix a ladder with at least two columns, either physical seam, and a vertex m. A supported set A has four vertices with labels strictly below the label of m. Deleting A together with m disconnects the literal ladder graph, and deleting A together with some vertex y outside A with label strictly below the label of m also disconnects the graph.

**Definition 1.3 (Complex of supported four-sets).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Anshu Agarwal; Biplab Basak; Utkarsh Dubey; Debolina Ghosh (2026). *The k-cut complexes of circular and Möbius ladders*. DOI: [10.48550/arXiv.2612.16996](https://doi.org/10.48550/arXiv.2612.16996). URL: <https://arxiv.org/abs/2612.16996v1>.

*Commentary.*

Its faces are the nonempty subsets of the supported four-sets for the given seam and maximum label.

**Theorem 1.4 (Maximal faces of the supported complex).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex_maximal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex_maximal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anshu Agarwal; Biplab Basak; Utkarsh Dubey; Debolina Ghosh (2026). *The k-cut complexes of circular and Möbius ladders*. DOI: [10.48550/arXiv.2612.16996](https://doi.org/10.48550/arXiv.2612.16996). URL: <https://arxiv.org/abs/2612.16996v1>.

*Commentary.*

A face is maximal exactly when it is one of the supported four-sets. Each face lies in a supported four-set, and any inclusion between two supported four-sets is an equality since both have four vertices.

**Theorem 1.5 (A good split tree gives a pure shelling of rank four).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex_shellable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex_shellable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anshu Agarwal; Biplab Basak; Utkarsh Dubey; Debolina Ghosh (2026). *The k-cut complexes of circular and Möbius ladders*. DOI: [10.48550/arXiv.2612.16996](https://doi.org/10.48550/arXiv.2612.16996). URL: <https://arxiv.org/abs/2612.16996v1>.

*Commentary.*

Assume the supported family is nonempty and has a finite tree of good vertex splits. At each split list the avoiding branch first. The child enumerations handle pairs within a branch. For an earlier avoiding facet E and a later containing facet A, the splitter v lies in A ∖ E. The given cofacet B precedes A in the avoiding branch and satisfies A ∖ B = {v}. The resulting order enumerates every maximal face exactly once, and all have four vertices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.GoodVertexSplits`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex_maximal_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSetComplex_shellable`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.supportedFourSets`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles](FourDeletionTreeTriangles.md)
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling](LadderCut3Shelling.md)
