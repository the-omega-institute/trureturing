# Fresh uniform bath and lookup-table rows

## Abstract

The state of a reversible Boolean learner retains the outgoing row bits in a sixteen-chunk ring.

The state consists of a three-bit stimulus, two three-bit spatial frames, three four-bit gate tables and a forty-eight-bit ring. Each step advances the stimulus by three modulo eight. Each axis selects a two-bit row in its gate table from the old stimulus, in the orders (bit 0, bit 1), (bit 0, bit 2), (bit 1, bit 2), with the first bit least significant. The law is a fixed family of three four-bit tables. The incoming ring chunk occupies the lowest three bits and the outgoing chunk is inserted at the highest three bits. BitAt denotes a one-bit row read. Lane reads one bit of a three-bit word; Chunk reads three bits at offset three times its index. The fields e, g and ring select the stimulus, gates and ring.

**Theorem 1.1 (The complete update has a two-sided inverse).**

$$\forall l: \operatorname{Gates}, s: \operatorname{State},\\{}\operatorname{undo}\left(l, \operatorname{step}\left(l, s\right)\right) = s \land \operatorname{step}\left(l, \operatorname{undo}\left(l, s\right)\right) = s$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.reversible_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a selected row, the outgoing bit equals the incoming bit XOR the target bit XOR the old row. XOR that outgoing bit into the selected row. To reverse, first read the outgoing bit and recover the old gate; the recovered row and target determine the incoming bit. Undo the stimulus advance and restore the ring with the incoming chunk. The old current frame is archived as the new past frame, and the displacement is cancelled by recomputing the old prediction error. These operations reverse each other for every initial state and fixed law.

**Theorem 1.2 (Uniform incoming chunks fix each visited row during the fresh horizon).**

$$\forall l: \operatorname{Gates}, s: \operatorname{State}, b: \operatorname{BitVec}\left(3\right), n: Nat, a: \operatorname{Fin}\left(3\right), j: \operatorname{BitVec}\left(2\right),\\{}(\forall i: \operatorname{Fin}\left(16\right), \operatorname{chunk}\left(\operatorname{ring}\left(s\right), \operatorname{val}\left(i\right)\right) = b) \land n \leq 16 \Rightarrow\\{}\operatorname{bitAt}\left(\operatorname{g}\left(\operatorname{run}\left(l, s, n\right), a\right), j\right) = (\text{if }\operatorname{Visited}\left(\operatorname{e}\left(s\right), n, a, j\right)\text{ then }\operatorname{xor}\left(\operatorname{bitAt}\left(l(a), j\right), \operatorname{lane}\left(b, a\right)\right)\text{ else }\operatorname{bitAt}\left(\operatorname{g}\left(s, a\right), j\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.uniformBath_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Visited means that the stimulus s.e, advanced by three modulo eight, selects row j on axis a in one of the first n steps. Run law s n iterates the update n times. All sixteen initial chunks equal the three-bit word b. During the first sixteen steps the incoming chunk still comes from the initial ring, so each selected row is set to its law bit XOR the corresponding bit of b. A row which has not yet been selected retains its initial value.

Induct on the number of steps. At a fresh step, compare the selected row with j. If they agree the row-read law gives the required value directly. Otherwise the row is unchanged and the induction hypothesis gives the result. The bound includes n = 0 and n = 16. Further steps may read bits previously inserted at the high end of the ring, so the fresh-horizon premise is required.

**Theorem 1.3 (The sum of successive gate changes equals the endpoint Hamming distance).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.uniformBath_total_gate_flips`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.uniformBath_total_gate_flips` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each selected row is written to the law bit XOR the corresponding uniform bath bit. A visit to an already selected row cannot change it again in the fresh horizon. Sum the one-row distances over the three four-row tables and the first n steps.

With complete row coverage, the row law identifies every endpoint bit with its bath-adjusted target. The endpoint theorem then gives the distance to that target.

**Theorem 1.4 (A fresh initially empty ring stores one set bit per gate flip).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.cold_ring_weight_eq_gate_flips`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.cold_ring_weight_eq_gate_flips` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The outgoing chunk records exactly the three selected-row changes. During the first sixteen steps, every incoming chunk from an initially zero ring is zero. No earlier outgoing bit has reached the incoming position yet. The ring weight therefore accumulates exactly the successive Hamming distances.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.cold_ring_weight_eq_gate_flips`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.reversible_step`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.uniformBath_row`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows.uniformBath_total_gate_flips`
