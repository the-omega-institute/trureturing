# The sixteen-element field in polynomial coordinates

## Abstract

Four binary coordinates carry the field operations used for the spike.

**Definition 1.1 (Bit representation of the field).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesField.F16`

*Formalization.* `D5/S3/Combinatorics/Matroids/Spikes/MoralesField.F16` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Identify a code with the four coefficients in the basis 1, z, z², z³. Addition uses bitwise XOR. Multiplication uses shift and XOR, reducing each fourth-degree term by z⁴ = z + 1. Inversion searches for a code whose product with the input is one, with zero assigned inverse zero.

The finite law checks establish the field structure used to compute the ranks of the endpoint column spans.

**Theorem 1.2 (Cardinality of the explicit field).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesField.card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesField.card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are sixteen codes, one for every choice of four binary coefficients.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesField.F16`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesField.card`
