# Field reconstruction on the fixed-cell cube

## Abstract

Causal field reconstruction and archive-sensitive prediction on the eight-site cube.

**Theorem 1.1 (Known vacuum neighbors give causal field recovery).**

$$\exists d \in History \to History,\; Field = Compose\left(d, Visible\right) \land \left(\forall f \in History,\; \forall g \in History,\; \forall t \in Nat,\; \left(\forall s \in Nat,\; s < t \Rightarrow f\left(s\right) = g\left(s\right)\right) \Rightarrow d\left(f, t\right) = d\left(g, t\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures.known_neighbors_causal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A scenario specifies the initial complete cell and the command schedule at site zero. The other seven sites start at (0, 0, 42) and receive zero commands. A history assigns a frame to each natural-number tick. Visible and Field map a scenario to the current-frame history and the incoming-field history at site zero. The decoder simulates the other sites using their known inputs, feeding in the observed frame from site zero. Its field output at tick t uses the observed frames strictly before t.

**Theorem 1.2 (A neighboring archive change reaches the second observed current).**

$$\forall W \in Cube,\; \forall a \in Frame,\; \forall c \in Site \to Control,\; \forall d \in Site \to Control,\; a \ne Past\left(At\left(W, 1\right)\right) \Rightarrow \left(\left(\forall i \in Site,\; Current\left(At\left(ReplaceArchive\left(W, a\right), i\right)\right) = Current\left(At\left(W, i\right)\right)\right) \land \left(At\left(ReplaceArchive\left(W, a\right), 0\right) = At\left(W, 0\right) \land \left(At\left(Step\left(ReplaceArchive\left(W, a\right), c\right), 0\right) = At\left(Step\left(W, c\right), 0\right) \land Current\left(At\left(Step\left(Step\left(ReplaceArchive\left(W, a\right), c\right), d\right), 0\right)\right) \ne Current\left(At\left(Step\left(Step\left(W, c\right), d\right), 0\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures.unknown_neighbor_nonrecovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start from an arbitrary cube W and replace only the archive of its x-neighbor at site one by a different frame a. Write U for the resulting cube. Both runs use the same first and second rewrite vectors c and d. At reads a complete cell, Past reads its archive, Current reads its current frame, and Step applies the given rewrite vector for one synchronous update. The initial current arrays agree. The archive difference first changes the neighbor's current. The mixer's x-coordinate swap is injective and the other two reads agree, so the second current at site zero differs even though its full cells agreed at ticks zero and one. The target recovery criterion then rules out recovering that current solely from those two local cells.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures.known_neighbors_causal`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures.unknown_neighbor_nonrecovery`
- Dependency: [D5/S3/StatisticalMechanics/CellularAutomata/FixedCellReconstruction](FixedCellReconstruction.md)
