# Separated palettes

## Abstract

Ramsey numbers and separated palette packings.

**Definition 1.1 (The least forcing order).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking.triangleRamseyNumber`

*Formalization.* `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking.triangleRamseyNumber` (`✓ std3`).

*Citation.* OpenAI (2026). *Ten Proofs, Chapter 9: Multicolor triangle Ramsey numbers*. URL: <https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=234>.

*Commentary.*

The multicolor triangle Ramsey number is the infimum of the orders at which every complete-graph edge coloring with the given number of colors has a monochromatic triangle.

**Theorem 1.2 (Exponential lower bound on a packing of palettes).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking.exists_stage_palette_packing_exp`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking.exists_stage_palette_packing_exp` (`✓ std3`). ∎

*Citation.* OpenAI (2026). *Ten Proofs, Chapter 9: Multicolor triangle Ramsey numbers*. URL: <https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=234>.

*Commentary.*

For positive j and s and a at least two, pack palettes of size a times s in a universe of size j times a times s. The separation condition and the exponential estimate give a lower bound on the number of palettes for the recursive coloring.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking.exists_stage_palette_packing_exp`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking.triangleRamseyNumber`
