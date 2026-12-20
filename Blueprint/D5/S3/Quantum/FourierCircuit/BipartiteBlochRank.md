# Actual Bloch rank constrains block-constant Born profiles

## Abstract

Actual Bloch rank constrains block-constant Born profiles

**Theorem 1.1 (The exact rank condition for two pairs).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_born_block`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_born_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the Gram of four real three-dimensional Bloch columns has the two-pair block form, with within-pair entries 2a−1 and 2b−1 and all four cross entries 2p−1. If a and b are both below one, then (2p−1)² = ab. In particular a constant one-half cross probability forces ab = 0 and excludes a two-pair profile with both a and b strictly between zero and one.

**Theorem 1.2 (The rank condition characterizes single-sector realization).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.born_block_realizable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.born_block_realizable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For both within-pair probabilities in the interval from zero up to one, excluding one, the relation exactly characterizes realization by four columns in real three-space. The construction handles a zero within-pair probability directly. Joint compatibility of sector phases and transport remains outside this single-sector statement.

**Theorem 1.3 (The rank condition with one twin pair).**

Lean statement: `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_twin_block`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_twin_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the unit-diagonal Gram of four real three-dimensional columns. The twin pair has signed inner product u≠1. The two twins have the same signed overlaps c and d with the first and second singleton columns, whose mutual signed overlap is e. Then (1+u)(1−e²)=2(c²+d²−2cde).

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_born_block`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.actual_twin_block`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/BipartiteBlochRank.born_block_realizable_iff`
