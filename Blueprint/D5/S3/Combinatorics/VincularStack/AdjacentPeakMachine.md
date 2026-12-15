# Sortable Inputs of the Adjacent Peak Stack

## Abstract

The adjacent peak stack gives a pattern-avoidance characterization of its sortable inputs.

**Theorem 1.1 (The sortable inputs).**

Lean statement: `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.peak_sortable_iff_avoid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.peak_sortable_iff_avoid` (`✓ std3`). ∎

*Citation.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

For each word with distinct natural-number entries, the stack output avoids 231 if and only if the input avoids 1324 and 2314. The adjacent stack guard agrees with its classical counterpart. At each new left-to-right minimum the stack emits the entries above the previous minimum. The resulting blocks must each avoid 213 and their output concatenation must decrease.

**Theorem 1.2 (Pattern containment in a subword).**

Lean statement: `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.has1324Or2314_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.has1324Or2314_mono` (`✓ std3`). ∎

*Citation.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

A witness for either forbidden pattern in a subword remains a witness in the whole word.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.has1324Or2314_mono`
- Truth anchor: `D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.peak_sortable_iff_avoid`
