# Relative rigidity under ordinary subdivision

## Abstract

Relative rigidity under ordinary subdivision

**Theorem 1.1 (Pinned vertices preserve the first-move criterion).**

Lean statement: `D5/S3/Topology/StableCategory/RelativeOriginalRigidity.relative_chain_fixes_original_vertices`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RelativeOriginalRigidity.relative_chain_fixes_original_vertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

If each unpinned original vertex is the unique admissible image on its incident maximal faces, the first-step rigidity criterion propagates at every ordinary subdivision depth. At the pinned vertices the hypothesis fixes the images throughout.

**Theorem 1.2 (A five-triangle disk obstructs a relative fold).**

Lean statement: `D5/S3/Topology/StableCategory/RelativeOriginalRigidity.no_fold_onto_facet_124`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RelativeOriginalRigidity.no_fold_onto_facet_124` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

The outside vertices 0 and 3 have singleton intersections of their incident facets. A common-depth contiguity chain starting at identity and fixing the original vertices of triangle 124 therefore cannot have image in that triangle's subdivision.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/RelativeOriginalRigidity.no_fold_onto_facet_124`
- Truth anchor: `D5/S3/Topology/StableCategory/RelativeOriginalRigidity.relative_chain_fixes_original_vertices`
- Dependency: [D5/S3/Topology/BarycentricBaseRigidity](../BarycentricBaseRigidity.md)
