# Realization of relative derived subdivision

## Abstract

Realization of relative derived subdivision

**Theorem 1.1 (Relative derived subdivision realizes the original complex).**

Lean statement: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.realizationHomeomorph`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.realizationHomeomorph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Split the weights of retained faces among their old vertices. Keep all exterior flag weights. The composite recovers ordinary barycentric coordinates, and each old part can be represented by a flag of its subfaces.

**Theorem 1.2 (The homeomorphism preserves the retained subcomplex).**

Lean statement: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.realizationHomeomorph_mem_base_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.realizationHomeomorph_mem_base_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

A point belongs to the retained subcomplex precisely when all its exterior weights vanish.

**Theorem 1.3 (A relative derived cone has contractible realization).**

Lean statement: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.contractibleSpace_relativeCone`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.contractibleSpace_relativeCone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Transport the continuous cone contraction through the relative realization homeomorphism.

## References

- Truth anchor: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.contractibleSpace_relativeCone`
- Truth anchor: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.realizationHomeomorph`
- Truth anchor: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization.realizationHomeomorph_mem_base_iff`
- Dependency: [D5/S3/Geometry/FiniteRelativeSimplicialCollapse](../../Geometry/FiniteRelativeSimplicialCollapse.md)
- Dependency: [D5/S3/Topology/BarycentricRealization](../BarycentricRealization.md)
- Dependency: [D5/S3/Topology/RelativeDerivedContiguity](../RelativeDerivedContiguity.md)
