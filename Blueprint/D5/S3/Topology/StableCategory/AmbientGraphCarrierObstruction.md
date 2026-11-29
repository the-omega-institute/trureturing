# Homologous routes obstruct ambient graph factors

## Abstract

Homologous routes obstruct ambient graph factors

**Theorem 1.1 (Exact subcomplexes identify the integrals of two routes).**

Lean statement: `D5/S3/Topology/StableCategory/AmbientGraphCarrierObstruction.same_closed_integrals_of_exact_sides`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AmbientGraphCarrierObstruction.same_closed_integrals_of_exact_sides` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

The restrictions of a closed cochain have potentials on the two full subcomplexes. The integral along the connecting walk is the same difference of potentials on each side. This identifies the total integrals of the two routes with common endpoints.

**Theorem 1.2 (A support condition obstructs a graph factor on three homologous routes).**

Lean statement: `D5/S3/Topology/StableCategory/AmbientGraphCarrierObstruction.no_graph_factor_on_homologous_routes`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AmbientGraphCarrierObstruction.no_graph_factor_on_homologous_routes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Every triangle collapses under a map to a graph, so each symmetric edge weight with zero diagonal pulls back to a closed cochain. A cut in the carrier of the first route gives integral one. Restricting the weight successively to the two other route carriers preserves that integral. The common carrier misses the cut, so the restricted weight vanishes.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/AmbientGraphCarrierObstruction.no_graph_factor_on_homologous_routes`
- Truth anchor: `D5/S3/Topology/StableCategory/AmbientGraphCarrierObstruction.same_closed_integrals_of_exact_sides`
- Dependency: [D5/S3/Topology/StableCategory/AlternatingContactCocycle](AlternatingContactCocycle.md)
