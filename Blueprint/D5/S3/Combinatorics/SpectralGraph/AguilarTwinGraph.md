# Aguilar's twin graph conjecture

## Abstract

Connected twin graphs with simple Laplacian spectrum exist at every order at least seven.

**Theorem 1.1 (Every order at least seven admits a twin graph).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/AguilarTwinGraph.aguilar_twin_graph_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/AguilarTwinGraph.aguilar_twin_graph_exists` (`✓ std3`). ∎

*Resolves.* `Problems/aguilar-2019-twin-graphs` (proved) by `D5/S3/Combinatorics/SpectralGraph/AguilarTwinGraph.aguilar_twin_graph_exists`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aguilar-2019-twin-graphs","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/AguilarTwinGraph.aguilar_twin_graph_exists","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Cesar O. Aguilar (2020). *Strongly Uncontrollable Network Topologies*. DOI: [10.1109/TCNS.2019.2951665](https://doi.org/10.1109/TCNS.2019.2951665). URL: <https://arxiv.org/abs/1911.06398v1>.

*Commentary.*

For every natural number n at least seven, there is a connected simple graph on Fin(n) whose real Laplacian characteristic polynomial splits and has distinct roots. The same graph contains the integer part of half of one less than n in pairwise vertex-disjoint twin pairs. Each pair consists of distinct vertices with equal neighborhoods after the other endpoint is removed. Every family of disjoint twin pairs in the witness has size at most that many pairs.

Definition III.1 counts twin pairs in graphs with simple Laplacian spectrum. Overlapping twin pairs would give independent difference eigenvectors with the same eigenvalue, so the count agrees with the maximum size of a disjoint family. Connectedness also follows from simplicity because the zero eigenvalue has multiplicity equal to the number of connected components.

The odd graph doubles a rooted antiregular graph and adds a vertex adjacent to the root pair. The pair-difference labels are distinct. Root-coordinate nonvanishing gives simplicity of the pair-constant quotient and separates its spectrum from the even labels. A determinant congruence modulo four separates the remaining odd label. Coning the odd graph gives the next even order and preserves its twin pairs. The odd graph has connected complement, which excludes the old order from its spectrum and ensures simplicity after coning.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/AguilarTwinGraph.aguilar_twin_graph_exists`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/LaplacianCone](LaplacianCone.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/OddTwinGraphSpectrum](OddTwinGraphSpectrum.md)
