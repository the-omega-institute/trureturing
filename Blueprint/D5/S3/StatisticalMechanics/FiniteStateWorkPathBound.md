# Finite path bounds for information engines

## Abstract

The Gibbs diagonal floor yields a strict coefficient in the finite cascade work bound.

**Theorem 1.1 (Restricting the input block loses diagonal mass).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.blockRestriction_colSum_le`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.blockRestriction_colSum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a finite column-stochastic matrix on block and memory pairs, fix the incoming block and the outgoing memory. The sum over the incoming memories and outgoing blocks is at most M minus (M minus one) times delta, where M is the number of blocks and delta is a nonnegative uniform lower bound on the diagonal. Each other block excludes its own diagonal entry from the associated column.

**Theorem 1.2 (The physical path sum contracts to memory transfers).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.physical_pathSum`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.physical_pathSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a deterministic block list and any joint initial memory weights, the finite sum of the path probabilities times exp of the real tilt times the extracted work equals the initial row times the ordered product of block-restricted transfer matrices times the all-ones column. Each cycle contributes its endpoint energy increment in units of kT. The deterministic switch at the start of each segment loads the input block, retains memory and contributes zero work. This is the segment-first ordering of Merhav, arXiv:2611.33984v1, Section 3 and Appendix D.

**Theorem 1.3 (The finite path law preserves the initial mass).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathProbability_sum`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathProbability_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Summing the probability products over the initial memory and all successive states gives the sum of the initial memory weights. The zero tilt reduces each cycle to its row-stochastic kernel.

**Theorem 1.4 (The finite mean-work bound has a strict per-block coefficient).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.meanWork_le`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.meanWork_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Fix any finite cascade of Gibbs-balanced endpoint kernels with strictly positive diagonal floors and a normalized joint initial memory law. With M greater than one blocks, S memory states and J input blocks, the mean extracted work in units of kT is at most log S plus J times log lambda. Here delta is the product of the stage floors and lambda equals M minus (M minus one) times delta, so one is at most lambda and lambda is strictly below M. The bound holds for every deterministic block list.

**Theorem 1.5 (Repeating an input block with singleton memory).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.oneStage_meanWork`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.oneStage_meanWork` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For one stage with singleton memory, a normalized initial law, and J repetitions of the same incoming block, the mean work is J times the mean endpoint energy increment for that block. The deterministic load resets the incoming block at each segment, and the unique memory state carries no information between segments.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.blockRestriction_colSum_le`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.meanWork_le`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.oneStage_meanWork`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.physical_pathSum`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathProbability_sum`
