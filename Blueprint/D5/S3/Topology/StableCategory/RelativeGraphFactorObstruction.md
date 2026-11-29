# Graph factor obstruction in a retracting neighborhood

## Abstract

Graph factor obstruction in a retracting neighborhood

**Theorem 1.1 (A retracting neighborhood forces injective endpoints).**

Lean statement: `D5/S3/Topology/StableCategory/RelativeGraphFactorObstruction.injective_endpoint_of_retracting_neighborhood`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RelativeGraphFactorObstruction.injective_endpoint_of_retracting_neighborhood` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Assume the ambient incident-maximal-face criterion and a full radius-one neighborhood. At the chosen subdivision depth, the neighborhood retracts to the base, which satisfies the criterion in itself. The ambient criterion fixes the original vertices. The walk bound and subdivision of the full neighborhood keep every row in that neighborhood. Its retraction turns the chain into a self-chain of the rigid subdivided base, where the endpoint fixes all vertices.

**Theorem 1.2 (An injective endpoint through a graph has source dimension at most one).**

Lean statement: `D5/S3/Topology/StableCategory/RelativeGraphFactorObstruction.no_graph_factor_of_injective_endpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RelativeGraphFactorObstruction.no_graph_factor_of_injective_endpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

The first map of the factorization is injective. The image of each face has the same cardinality as the face and is contained in the graph.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/RelativeGraphFactorObstruction.injective_endpoint_of_retracting_neighborhood`
- Truth anchor: `D5/S3/Topology/StableCategory/RelativeGraphFactorObstruction.no_graph_factor_of_injective_endpoint`
- Dependency: [D5/S3/Topology/RelativeConeRigidity](../RelativeConeRigidity.md)
