# First recirculation and clamped gate equilibria

## Abstract

The finite learner ring returns its first emitted chunk and distinguishes its gate update from that of a continuously clamped external input.

**Theorem 1.1 (The first emitted chunk specifies the gate change relative to any clamped input).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/BathRecirculation.first_wrap_gate_delta`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/BathRecirculation.first_wrap_gate_delta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any three-axis law and any learner state. Let the state at tick k be the result of k updates. The incoming chunk of the tick-sixteen state equals the outgoing chunk of the tick-one state. On any axis, compare the tick-seventeen gate with the gate obtained from the tick-sixteen state using any externally supplied three-bit chunk. Their XOR is the bit at the selected row of the old stimulus given by the XOR of the corresponding lanes of the returned and externally supplied chunks; all other row positions in this difference are zero.

Follow the first emitted chunk across the fifteen subsequent shifts. It moves one position downward per shift. Both updates have the same old gate, law and selected row, so the common terms cancel in their XOR. The lane and row insertion distribute over XOR. The result applies to initially empty, all-ones or arbitrary rings and compares gate tables only.

**Theorem 1.2 (The fixed gate state under every stimulus is exactly the bath-adjusted law).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/BathRecirculation.clamped_equilibrium_iff`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/BathRecirculation.clamped_equilibrium_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a law, a family of three four-bit gate tables, and an externally clamped three-bit chunk. Every stimulus leaves the gate tables unchanged if and only if each row equals the corresponding law bit XOR the bath bit for that axis. Each row is selected by some stimulus. A zero change at that row forces the emitted bit to be zero, and conversely this equality makes every selected-row change zero.

A continuously clamped all-zero chunk gives the true law, while a continuously clamped all-one chunk gives its bitwise complement. A finite initially uniform ring supplies the prescribed chunk only during its fresh horizon. The classification concerns gate equilibria with external input and does not require the stimulus, frames or the closed ring to remain fixed.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/BathRecirculation.clamped_equilibrium_iff`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/BathRecirculation.first_wrap_gate_delta`
- Dependency: [D5/S3/StatisticalMechanics/CellularAutomata/UniformBathRows](UniformBathRows.md)
