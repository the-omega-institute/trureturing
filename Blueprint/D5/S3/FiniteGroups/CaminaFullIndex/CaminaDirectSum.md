# A projective centralizer for a direct sum

## Abstract

An element of order three commuting with an invertible one-plus-two block.

**Definition 1.1 (One-plus-two block matrix).**

$$\forall\operatorname{a00}\operatorname{a11}\operatorname{a12}\operatorname{a21}\operatorname{a22}:\operatorname{Field64},\operatorname{oneTwoBlock}(\operatorname{a00},\operatorname{a11},\operatorname{a12},\operatorname{a21},\operatorname{a22})=\operatorname{MatrixOfRows}((\operatorname{a00},0,0),(0,\operatorname{a11},\operatorname{a12}),(0,\operatorname{a21},\operatorname{a22}))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum.oneTwoBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first diagonal block is a00. The other diagonal block has successive rows a11 and a12, then a21 and a22. All entries outside these blocks are zero.

**Theorem 1.2 (Centralizer of a direct sum).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum.three_dvd_centralizer_of_one_two_block`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum.three_dvd_centralizer_of_one_two_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an invertible one-plus-two block, multiplication by a unit of order three on the line gives a commuting projective element of order three.

**Theorem 1.3 (Order of the cubic unit quotient).**

$$(64^3-1)/(64-1)=4161\land3\mid4161$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum.extension_projective_unit_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quotient (64 cubed minus 1) divided by (64 minus 1) is 4161, which is divisible by 3.

## References

- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum.extension_projective_unit_card`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum.oneTwoBlock`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaDirectSum.three_dvd_centralizer_of_one_two_block`
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate](CaminaCandidate.md)
