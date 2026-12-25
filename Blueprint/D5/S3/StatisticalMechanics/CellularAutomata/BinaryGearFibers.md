# Exact fibers of the nested binary gear

## Abstract

The parity readout compares the two current frames of a pair of binary cells.

**Theorem 1.1 (All output corners have exactly 512 preimages).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the two past frames and the outer current frame independently. The inner current frame is uniquely determined by its parity with the outer current frame.

For independent layers with independently prescribed outputs, take the product of the corresponding single-layer fibers. Each contributes 512 possibilities, and zero layers give the empty product of size one.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers.coarse_fiber_card`
