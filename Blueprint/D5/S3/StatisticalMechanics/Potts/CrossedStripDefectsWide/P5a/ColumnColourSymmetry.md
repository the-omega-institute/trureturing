# Colour symmetry of strip transitions

## Abstract

Colour symmetry of strip transitions

**Theorem 1.1 (Checking successors on colour orbit representatives).**

$$(\forall r \in Representatives, L\left(r\right) \sim C\left(label\left(r\right)\right)) \Rightarrow (\forall p \in Columns, L\left(p\right) \sim C\left(label\left(p\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/ColumnColourSymmetry.check_representatives` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin; OEIS Foundation Inc. (2013). *OEIS A229641: exact-defect canonical three-colour arrays*. URL: <https://oeis.org/A229641>.

*Commentary.*

Let L(p) be the list of labels of the successors of column p at a fixed defect count, and let C give the proposed successor list for each label. Assume the labelling is invariant under colour renaming. Here r ranges over the 41 representatives, p over all columns, and the relation is list permutation. Permuting the colour labels of both columns preserves the number of monochromatic bonds. The same permutation carries the successors of a column bijectively to the successors of its representative. It also preserves each successor's class, so the projected lists agree up to permutation and retain every multiplicity.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/ColumnColourSymmetry.check_representatives`
- Dependency: [D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/HardinA229538Strip](HardinA229538Strip.md)
