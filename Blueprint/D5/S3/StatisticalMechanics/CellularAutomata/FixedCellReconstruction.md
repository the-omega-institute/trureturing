# Reconstruction of coupled Boolean cells

## Abstract

A second-order Boolean cell keeps its previous frame and updates its six-bit control by a permutation.

Cell is the triple consisting of the old three-bit frame, the current three-bit frame and a six-bit control. The supplied phase r is a bijection of the control words. The three adjacent two-bit codes of a control select the four Boolean modes false, true, the first input and NAND. At axis k the inputs are the old current-frame bits at axes k+1 and k+2 modulo three. The three-bit external field e and six-bit rewrite d are kept as parameters. The forward update archives the old current frame, XORs the old frame with the old-control force and external field, and applies r after XORing the old control with d.

**Theorem 1.1 (Both cell inverse laws).**

$$\forall r: (\operatorname{Perm}\left(\operatorname{BitVec}\left(6\right)\right)), e: \operatorname{BitVec}\left(3\right), d: \operatorname{BitVec}\left(6\right), s: \operatorname{Cell},\\{}\operatorname{cellUndo}\left(r, e, d, \operatorname{cellStep}\left(r, e, d, s\right)\right) = s \land \operatorname{cellStep}\left(r, e, d, \operatorname{cellUndo}\left(r, e, d, s\right)\right) = s$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.cell_roundtrip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the inverse phase on the new control, then XOR with d. The archived old current frame and the reconstructed control determine the same force as in the forward step. XORing the force and field into the new current frame returns the old past frame. The argument works in both directions.

**Theorem 1.2 (A synchronous world reconstructs its field from archived frames).**

$$\forall I: \operatorname{Type}, r: (\operatorname{Perm}\left(\operatorname{BitVec}\left(6\right)\right)),\\{}M: (I \to \operatorname{BitVec}\left(3\right)) \to (I \to \operatorname{BitVec}\left(3\right)), d: I \to \operatorname{BitVec}\left(6\right),\\{}s: I \to \operatorname{Cell},\\{}\operatorname{worldUndo}\left(r, M, d, \operatorname{worldStep}\left(r, M, d, s\right)\right) = s \land \operatorname{worldStep}\left(r, M, d, \operatorname{worldUndo}\left(r, M, d, s\right)\right) = s$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.world_roundtrip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any site type I, the world is a function from I to Cell. The field mixer M maps the entire old current-frame function to a field at each site. The rewrite d is fixed as a function on sites. Every site archives its current frame during the synchronous update, so the inverse mixer uses exactly the original current-frame function. Apply the local two-sided inverse at each site and use extensional equality of worlds.

**Theorem 1.3 (A parent and its twice-updated child reconstruct each other).**

$$\forall r: (\operatorname{Perm}\left(\operatorname{BitVec}\left(6\right)\right)), e: \operatorname{BitVec}\left(3\right), s: \operatorname{Cell} \times \operatorname{Cell},\\{}\operatorname{childUndo}\left(r, e, \operatorname{childStep}\left(r, e, s\right)\right) = s \land \operatorname{childStep}\left(r, e, \operatorname{childUndo}\left(r, e, s\right)\right) = s$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.child_roundtrip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here s is the parent-child pair. During a parent step the child takes two local steps with zero rewrite and field equal to the old parent current frame. The parent rewrite is the new child control XOR 42. Undo the parent with that retained child control. The archived old parent current determines the field for each of the child's two inverse steps. Reversing in this order recovers both complete cells. The parent field e is a fixed input in each direction.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.cell_roundtrip`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.child_roundtrip`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.world_roundtrip`
