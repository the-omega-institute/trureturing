# Strong collapse after removing an exterior singleton label

## Abstract

Strong collapse after removing an exterior singleton label

**Theorem 1.1 (Removing an exterior singleton label lets us erase its vertex from every carrier).**

Lean statement: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion.delete_carriers_after_singleton`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion.delete_carriers_after_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Process the carriers that still contain the deleted vertex in increasing size. Replace each label by its erased carrier if that face is exterior. When the erased carrier is retained, replace the label by an old vertex of that face.

## References

- Truth anchor: `D5/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion.delete_carriers_after_singleton`
- Dependency: [D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion](RelativeDerivedDominatedDeletion.md)
