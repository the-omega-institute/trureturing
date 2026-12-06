# Attaining weighted attachment

## Abstract

A ten-arc ornament attains the bound on an edgeless three-vertex base.

**Theorem 1.1 (Ten-arc witness).**

$$\operatorname{UnshiftedAttachment}\left(3, \operatorname{edgeless}\left(\operatorname{Fin}\left(3\right)\right), baseLabel, witness, witnessLabel\right) \land \operatorname{edgeCount}\left(witness\right) = 10$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/TenArcWitness.tenArcWitness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The base has labels 1, 2 and 3. The ornament has labels 4 through 14 and arcs 4→5, 4→8, 5→6, 6→8, 7→14, 8→13, 9→12, 12→7, 13→9 and 14→4. Labels 10 and 11 are isolated.

In increasing ornament label order the internal weights are (1, −2, −3, −2, −3, 1, 0, 0, 2, −1, 3). The equal positive and negative label sums at sites 1, 2 and 3 are 13, 12 and 14. Every vertex has weight zero after adding the weighted cross arcs.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/TenArcWitness.tenArcWitness`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments](../DDMOGThreeNodeOrnaments.md)
