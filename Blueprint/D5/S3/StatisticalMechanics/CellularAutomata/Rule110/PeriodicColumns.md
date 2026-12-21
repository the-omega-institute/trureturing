# Bit Columns of Periodic Rule 110

## Abstract

Each bit column evolves independently under Rule 110 on a periodic ring.

**Theorem 1.1 (Reading a bit column commutes with any number of updates).**

$$\forall n \in \mathbb{N},\; \forall w \in \mathbb{N},\; \forall c \in \operatorname{Fin}\left(w\right),\; \forall S \in \operatorname{Fin}\left(n+1\right) \to \operatorname{BitVec}\left(w\right),\; \forall t \in \mathbb{N},\; \forall j \in \operatorname{Fin}\left(n+1\right),\; \operatorname{read}\left(c, \operatorname{repeat}\left(wordStep, t, S, j\right)\right) = \operatorname{repeat}\left(scalarStep, t, (i: \operatorname{Fin}\left(n+1\right) \mapsto \operatorname{read}\left(c, S\left(i\right)\right)), j\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns.read_evolve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ring has n plus one cells with indices taken modulo its length. The local scalar rule is the disjunction of the center and right bits, conjoined with the negation of the conjunction of all three bits. The word rule applies the same operations bitwise to the three words.

The operation repeat is Lean Nat.repeat, applied to a step, a time and a seed, with the resulting row evaluated at a cell. The projection read selects column c at every cell. The formula compares its value at cell j after t word steps with t scalar steps from the projected seed. Induction on t uses the bit identities for disjunction, conjunction and complementation at the three periodic neighbor positions.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns.read_evolve`
