# Extending a two-colouring of a pentagonal core

## Abstract

Extending a two-colouring of a pentagonal core

**Theorem 1.1 (Two supporting vertices of the central facet).**

Lean statement: `D5/S3/Topology/StableCategory/PentagonColourCover.exists_separately_supported_colouring`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/PentagonColourCover.exists_separately_supported_colouring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Choose two eligible central vertices with distinct spoke values, one of them free. Colour that value opposite to the other. Each colour then has a supporting vertex p whose spoke value has the other colour. A monochromatic face in a spoke or connector omitting p cannot contain that spoke value, so it extends by p in the central facet or the other spoke. The geometric reduction from link cycles to the described core is given separately in the Library. With one pendant link cycle, the Library proof preserves an arbitrary entering-facet colouring by choosing eligible supports on the retained paths and treating the exceptional edge at the leaf. The rooted one-subdivision cover can therefore use these blocks in any position.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/PentagonColourCover.exists_separately_supported_colouring`
- Dependency: [D5/S3/Topology/BarycentricGraphDistance](../BarycentricGraphDistance.md)
