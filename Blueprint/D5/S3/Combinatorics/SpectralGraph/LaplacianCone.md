# Preservation of simplicity under coning

## Abstract

Preservation of simplicity under coning

**Theorem 1.1 (Preservation of simplicity under coning).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/LaplacianCone.cone_simple_lap_spectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/LaplacianCone.cone_simple_lap_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Cesar O. Aguilar (2020). *Strongly Uncontrollable Network Topologies*. DOI: [10.1109/TCNS.2019.2951665](https://doi.org/10.1109/TCNS.2019.2951665). URL: <https://arxiv.org/abs/1911.06398v1>.

*Commentary.*

Suppose a graph has simple real Laplacian spectrum and its complement is connected. The old order is excluded from the old spectrum. At the new order an eigenvector is determined by its apex coordinate, while at every other nonzero eigenvalue it restricts to an old eigenvector with eigenvalue one less. The cone is connected, so its zero eigenspace is a line.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/LaplacianCone.cone_simple_lap_spectrum`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/TwinGraphModel](TwinGraphModel.md)
