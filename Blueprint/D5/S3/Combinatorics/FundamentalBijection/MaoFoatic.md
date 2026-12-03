# Mao's Foatic telescoping identities

## Abstract

The first two conjectured telescoping functions in Mao's Table 4 work pointwise at every positive size.

The paper uses positions and values 1 through N. Lean represents size N as n + 1 and uses Fin (n + 1), with the paper label given by the value plus one. This includes the singleton permutation.

**Theorem 1.1 (Reading the canonical cycles).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_foataForward`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_foataForward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Rotate each cycle so its largest element comes first, retain singleton cycles, and put the cycles in increasing order of their maxima. The forward one-line word is their concatenation.

**Theorem 1.2 (The inverse at each letter).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.label_inverseAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.label_inverseAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Cut the word before each left-to-right maximum. The successor of a letter is the next letter in its block or the first letter of that block at its end. The result agrees on every letter with the repository's record-successor function.

**Theorem 1.3 (Evaluating the inverse permutation).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataInverse_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataInverse_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The inverse permutation evaluates at a letter by using the record-cut successor.

**Theorem 1.4 (Cutting the canonical word).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataInverse_foataForward`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataInverse_foataForward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Every cycle maximum starts a record block and every other letter in that block lies below its maximum. Following the block successors reconstructs the original permutation.

**Theorem 1.5 (Reading the recovered cycles).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataForward_foataInverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataForward_foataInverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The forward map is injective and therefore surjective on the finite permutation type. Applying it to the record-cut inverse recovers every permutation word.

**Theorem 1.6 (Complementing values).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

On the paper's labels, complement replaces each value a by N + 1 minus a and keeps its position.

**Theorem 1.7 (Reversing positions).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_reversal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Reversal reads the one-line word backwards and keeps its values.

For tau C, apply the Foata map, complement the values, apply the inverse Foata map, and complement the values again. For tau R, use one-line reversal in both places.

**Theorem 1.8 (Row 1, complement–complement).**

$$\forall N \ge 1, \forall \pi \in S_{N}, \left(fix_{1}\right)\left(\pi\right) - \left(fix_{N}\right)\left(\pi\right) = \left(fix_{1}\right)\left(\pi\right) - \left(fix_{1}\right)\left(\left(\tau_{C}\right)\left(\pi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.table4_row1` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-telescoping` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.table4_row1` and `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.table4_row2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-telescoping","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.table4_row1","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-telescoping","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.table4_row2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The canonical word ends in N exactly when the input fixes N. Complementing it sends that final N to 1. The inverse then sends 1 to N, and the outer complement turns this into a fixed point at 1.

**Theorem 1.9 (Row 2, reversal–reversal).**

$$\forall N \ge 1, \forall \pi \in S_{N}, \left(fix_{1}\right)\left(\pi\right) - \left(fix_{N}\right)\left(\pi\right) = -\left(fix_{N}\right)\left(\pi\right)-(-\left(fix_{N}\right)\left(\left(\tau_{R}\right)\left(\pi\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.table4_row2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The canonical word starts in 1 exactly when the input fixes 1. Reversing it moves 1 to the final position. The inverse then sends 1 to N, and the outer reversal turns this into a fixed point at N.

In each row, subtract the value of the proposed function at the Foatic image from its value at the input. Summing this pointwise identity around an orbit cancels the differences and gives average zero.

## References

- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataForward_foataInverse`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataInverse_apply`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.foataInverse_foataForward`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.label_inverseAt`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_complement`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_foataForward`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.oneLine_reversal`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.table4_row1`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.table4_row2`
- Dependency: [D5/S3/Combinatorics/ArrowThirtyTwoOneThreeDecomp](../ArrowThirtyTwoOneThreeDecomp.md)
