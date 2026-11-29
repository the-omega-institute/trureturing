# Gaps from the uniform chordal reconstruction bound

## Abstract

The dimension-independent reconstruction coefficient four gives explicit König–Lewis–Lin gaps in large dimensions.

**Theorem 1.1 (A fixed margin from dimension eighteen).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension.kll_chordal_gap_high_dimension`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension.kll_chordal_gap_high_dimension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The uniform chordal gain theorem gives a potential with every residual at most four. For d at least eighteen, the lower bound 447/100 on the square root of d+2 gives K_d at least 41/10.

**Theorem 1.2 (Quantitative margin at square parameters).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension.kll_chordal_gap_odd_square`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension.kll_chordal_gap_odd_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q at least five, q squared minus two is at least twenty-three. The fixed margin of one tenth is at least the reciprocal of 2^42 times q^7. The estimate holds for both parities of q.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension.kll_chordal_gap_high_dimension`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension.kll_chordal_gap_odd_square`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/UniformGainPotential](../../UniformGainPotential.md)
