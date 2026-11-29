# Lifting a binary cycle basis through a vertex splitting

## Abstract

Lifting a binary cycle basis through a vertex splitting

**Theorem 1.1 (A lifted binary cycle basis forces vertex injectivity).**

Lean statement: `D5/S3/Topology/StableCategory/CycleBasisVertexSplit.injective_of_binary_cycle_basis_lifts`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CycleBasisVertexSplit.injective_of_binary_cycle_basis_lifts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

The edge bijection preserves linear independence of the lifted basis. Hence the connected split graph has at least the original cycle rank. Computing both ranks from the edge and vertex counts forces equality of vertex counts and then injectivity. In a facet-dual block, splitting a facet into the components of its local overlap graph preserves every chosen triangle link cycle. This gives local overlap connectivity under the geometric hypotheses proved in the Library.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/CycleBasisVertexSplit.injective_of_binary_cycle_basis_lifts`
- Dependency: [D5/S3/Fourier/CharacterSelection/SimpleGraphCycleSpace](../../Fourier/CharacterSelection/SimpleGraphCycleSpace.md)
