# Collective writing on three registers

## Abstract

The cost of making a uniform event readable on three classical bits.

**Theorem 1.1 (The sharp weak-recording coefficient).**

Lean statement: `D5/S3/Quantum/Information/RecordWriting/SharpThreeRecordCost.three_record_cost_ratio_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/RecordWriting/SharpThreeRecordCost.three_record_cost_ratio_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wonyong Chung (2026). *The thermodynamic budget of objectivity*. URL: <https://arxiv.org/abs/2611.34909v1>.

*Commentary.*

The three bits start uniform in each branch. Each bath uses shared rates over the spectator coordinates. Either branch may interleave local baths and joint reversible permutations. Centered logarithmic densities and the eight-point root polytope bound the product of averaged activity and averaged entropy charge uniformly over all finite schedules. A common majority permutation after one locally pumped bit attains the limiting coefficient. The infimum of this cost divided by squared readout contrast tends to two.

## References

- Truth anchor: `D5/S3/Quantum/Information/RecordWriting/SharpThreeRecordCost.three_record_cost_ratio_tendsto`
- Dependency: [D5/S3/Quantum/Information/RecordWriting/LocalBathWeakRecording](LocalBathWeakRecording.md)
- Dependency: [D5/S3/Quantum/Information/RecordWriting/TwoRegister](TwoRegister.md)
