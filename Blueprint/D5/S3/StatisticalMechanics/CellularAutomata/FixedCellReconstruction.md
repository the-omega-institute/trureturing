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

**Theorem 1.4 (Exact fixed-field rewrite permission).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.permission_exact`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.permission_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The old current frame becomes the new archive. With the first-step field fixed, the first public frame uses the already-mounted control. To install any prescribed next control, apply the inverse phase and XOR with the old control. This characterizes the whole set of successors.

**Theorem 1.5 (Candidate and reachable successor counts).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.permission_counts`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.permission_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are 4096 cell states. Fixing only the archive leaves 512 candidates, and the fixed field then leaves exactly the 64 reachable successors indexed by the new control. A static snapshot that fixes only the current frame has a different 512-state fiber.

Fix the old world so that the mixer computes the same field as commands vary. Independent rewrites give the product of the local 64-element successor sets.

**Theorem 1.6 (Exact multiplicities for second-step public targets).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.nextTarget_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.nextTarget_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the starting cell and both external fields. The first public frame is independent of the first-step rewrite, and that rewrite selects the next control bijectively. A second-step target fixes precisely the needed three-bit force after undoing the field and archived-current XORs. For each axis one constant mode matches the desired output bit. The projection and NAND modes each contribute when their output also matches. Multiply the three local counts because the control chunks are independent. Every target is reachable, with multiplicity depending on the mounted frame and target.

**Theorem 1.7 (A minimum-Hamming command for any fixed-field two-step target).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.compileIntent_spec`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.compileIntent_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Hold the initial cell, phase equivalence, and both external fields fixed. Enumerate all 64 commands and retain those that realize the specified second-step public frame when the second command is zero. The previous target-fiber formula gives a positive product for every target. A list minimum thus returns a feasible command. Its key is 64 times the population count plus the unsigned command code. The code lies in 0 through 63, so the chosen command minimizes Hamming cost and chooses the smallest code among equal-cost feasible commands.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.cell_roundtrip`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.child_roundtrip`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.compileIntent_spec`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.nextTarget_fiber_card`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.permission_counts`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.permission_exact`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction.world_roundtrip`
