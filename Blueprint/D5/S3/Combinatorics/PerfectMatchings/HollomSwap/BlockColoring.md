# Sharp constructions for arbitrary hosts

## Abstract

Sharp constructions for arbitrary hosts

Each block consists of the two vertices with the same block index. Internal colours control the matching profile. The four edges between two distinct blocks belong to two alternate pairings.

**Definition 1.1 (Block).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.block`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The unordered edge between the two vertices with the specified block index.

**Theorem 1.2 (Block injective).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.block_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.block_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Different block indices determine different internal edges.

**Definition 1.3 (Blocks).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.blocks`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.blocks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite set of all internal edges, one for each of the m block indices.

**Theorem 1.4 (Perfect blocks).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.perfect_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.perfect_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The internal edges form a perfect matching on Fin m times Bool for every natural m.

**Theorem 1.5 (Mem blocks iff).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.mem_blocks_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.mem_blocks_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An unordered edge belongs to the block matching exactly when it is the internal edge of some block index.

**Definition 1.6 (Color by blocks).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use label l on edges within a block, and g on endpoints in distinct blocks after ordering the block indices increasingly.

**Theorem 1.7 (Color by blocks block).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The internal edge of a block has the supplied label of that block.

**Theorem 1.8 (Color by blocks of lt).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks_of_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks_of_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the block indices are already in strictly increasing order, the colour of the edge is the supplied cross-edge value g at those vertices.

**Theorem 1.9 (Dev blocks).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.dev_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.dev_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The deviation of the block matching at colour i is the number of block labels equal to i, minus n.

**Theorem 1.10 (Strict blocks).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.strict_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.strict_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If for every increasingly ordered pair of block indices and every pair of endpoint bits the sum of the absolute updated deviations exceeds the original score, the block matching is strict. The update removes the two internal labels and inserts the two cross-edge colours of the selected pairing.

**Definition 1.11 (Plain label).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.plainLabel`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.plainLabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Label each block by its index except that the block indexed by the chosen deficit colour is labelled with the chosen surplus colour.

**Theorem 1.12 (Dev plain label).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.dev_plainLabel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.dev_plainLabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct surplus and deficit labels, at n equal to one the integer size of a label fibre minus one is the indicator of the surplus label minus the indicator of the deficit label.

**Theorem 1.13 (Score profile).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.score_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.score_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct s and d, if the deviation at each colour of the block matching is the indicator of s minus the indicator of d, the score is two.

**Theorem 1.14 (Sum shift eq zero).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.sum_shift_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.sum_shift_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite integer profile of sum zero, subtracting two colour indicators and adding two colour indicators preserves sum zero. The four colours may repeat.

**Theorem 1.15 (Large coordinate strict).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.large_coordinate_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.large_coordinate_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a finite integer profile sums to zero and one coordinate is at least two, its sum of absolute values is greater than two.

**Theorem 1.16 (Rainbow witness).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.rainbow_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.rainbow_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every k, label Fin k blocks by their own indices. If complementing both endpoint bits preserves every cross-edge colour, the block matching is strict with score zero at target one.

**Theorem 1.17 (Unrestricted attained).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.unrestricted_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.unrestricted_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural k there is a colouring of Fin k times Bool and a strict perfect matching at target one. Its score is zero for k at most two and two otherwise. The arbitrary-host theorem uses this construction for positive k.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.block`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.block_injective`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.blocks`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks_block`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.colorByBlocks_of_lt`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.dev_blocks`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.dev_plainLabel`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.large_coordinate_strict`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.mem_blocks_iff`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.perfect_blocks`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.plainLabel`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.rainbow_witness`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.score_profile`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.strict_blocks`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.sum_shift_eq_zero`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.unrestricted_attained`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core](Core.md)
