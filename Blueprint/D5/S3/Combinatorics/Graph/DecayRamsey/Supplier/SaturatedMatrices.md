# Saturated matrices for the recursive stages

## Abstract

Saturated matrices and stage Ramsey lower bounds.

**Theorem 1.1 (Existence at the ceiling parameters).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices.exists_saturated_matrix_ceil`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices.exists_saturated_matrix_ceil` (`✓ std3`). ∎

*Citation.* OpenAI (2026). *Ten Proofs, Chapter 9: Multicolor triangle Ramsey numbers*. URL: <https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=234>.

*Commentary.*

For each alphabet size H at least two, there exists a saturated matrix with the ceiling-based width and row count. For every set of width plus one words, some row attains every symbol on that set.

**Theorem 1.2 (The exponential bound at a recursive stage).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices.recursivePaletteRamsey_exponential_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices.recursivePaletteRamsey_exponential_bound` (`✓ std3`). ∎

*Citation.* OpenAI (2026). *Ten Proofs, Chapter 9: Multicolor triangle Ramsey numbers*. URL: <https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=234>.

*Commentary.*

For H and a at least two with log H at most a, put k equal to H times a times the saturated-matrix row count. The k-color triangle Ramsey number is at least the k-th power of H divided by exp 4.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices.exists_saturated_matrix_ceil`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/SaturatedMatrices.recursivePaletteRamsey_exponential_bound`
- Dependency: [D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/RecursiveColoring](RecursiveColoring.md)
