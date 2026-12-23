# Exact fibers of the nested binary gear

## Abstract

The parity readout compares the two current frames of a pair of binary cells.

**Theorem 1.1 (All output corners have exactly 512 preimages).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the two past frames and the outer current frame independently. The inner current frame is uniquely determined by its parity with the outer current frame.

**Theorem 1.2 (Each independent layer contributes one factor of 512).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_depth_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_depth_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The preimage of a list of prescribed coarse outputs is the dependent product of the single-layer fibers. The outputs can differ between layers.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_depth_fiber_card`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_fiber_card`
