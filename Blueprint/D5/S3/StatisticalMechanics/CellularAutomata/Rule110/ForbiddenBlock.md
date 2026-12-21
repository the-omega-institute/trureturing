# A Forbidden Block in Rule 110 Images

## Abstract

The word 01010 is absent from every one-step Rule 110 image on a nonempty ring.

**Theorem 1.1 (Five consecutive cells cannot output 01010).**

$$\forall n \in \mathbb{N},\; \forall x \in \operatorname{Fin}\left(n+1\right) \to Bool,\; \forall i \in \operatorname{Fin}\left(n+1\right),\; (\operatorname{scalarStep}\left(x, i\right), \operatorname{scalarStep}\left(x, \operatorname{next}\left(i\right)\right), \operatorname{scalarStep}\left(x, \operatorname{next}\left(\operatorname{next}\left(i\right)\right)\right), \operatorname{scalarStep}\left(x, \operatorname{next}\left(\operatorname{next}\left(\operatorname{next}\left(i\right)\right)\right)\right), \operatorname{scalarStep}\left(x, \operatorname{next}\left(\operatorname{next}\left(\operatorname{next}\left(\operatorname{next}\left(i\right)\right)\right)\right)\right)) \ne (0, 1, 0, 1, 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/Rule110/ForbiddenBlock.no_alternating_zero_ended_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ring has n plus one cells. The function next advances one cell cyclically, and scalarStep applies the scalar Rule 110 update to the source x at the specified cell.

A zero central output comes either from two zero inputs at its center and right, or from three unit inputs. In the first case the next two outputs cannot be one and zero. In the second case the previous two outputs cannot be zero and one.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/Rule110/ForbiddenBlock.no_alternating_zero_ended_block`
- Dependency: [D5/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns](PeriodicColumns.md)
