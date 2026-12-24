# Five Foatic telescoping identities from Mao's Table 4

## Abstract

The five proposed telescoping identities hold at every positive size.

For a permutation of the labels 1 through N, A and B indicate fixed points at 1 and N, K indicates that N maps to 1, and E indicates exactly one cycle. Cycles include fixed points as singletons. Lean represents N by n + 1 and each paper label by its Lean index plus one.

The Foata bijection F puts each cycle's maximum first, orders the cycles by increasing maxima, and reads the resulting word. The action for the ordered pair X–Y applies F, X, the inverse Foata map, and Y in that order. C complements values, R reverses positions, and I inverts. Q² applies reversal and complement, and D applies inversion followed by Q².

**Definition 1.1 (Rotation by 180 degrees).**

$$\left(Q^{2}\right)\left(\pi\right) = C\left(R\left(\pi\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.rotation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Reverse the positions and then complement the values.

**Definition 1.2 (Antidiagonal reflection).**

$$D\left(\pi\right) = \left(Q^{2}\right)\left(\pi^{-1}\right)$$

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.antidiagonal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Invert the permutation and then rotate it by 180 degrees.

**Definition 1.3 (Foatic action).**

$$\left(\tau_{X-Y}\right)\left(\pi\right) = Y\left(\left(F^{-1}\right)\left(X\left(F\left(\pi\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.foatic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The actions X and Y are maps on permutations of the same size. Apply X to the Foata word and Y to the result of inverting the Foata bijection.

**Definition 1.4 (Last-to-first indicator).**

$$K\left(\pi\right) = [\pi\left(N\right) = 1]$$

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.lastToFirst` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The indicator is the integer 1 if the last label maps to the first and 0 otherwise.

**Definition 1.5 (Cycle count).**

$$\operatorname{cyc}\left(\pi\right) = \left|\{1, ..., N\} / \sim_{\pi}\right|$$

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.cycleCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The quotient identifies two labels exactly when they lie in the same cycle of the permutation. Its cardinality is a natural number and includes the singleton classes of fixed points.

**Definition 1.6 (One-cycle indicator).**

$$E\left(\pi\right) = [\operatorname{cyc}\left(\pi\right) = 1]$$

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.oneCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The indicator is the integer 1 if the cycle count is 1 and 0 otherwise.

**Theorem 1.7 (Rotation–complement).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = (-B\left(\pi\right) - K\left(\pi\right)) - (-B\left((C \circ F^{-1} \circ Q^{2} \circ F)(\pi)\right) - K\left((C \circ F^{-1} \circ Q^{2} \circ F)(\pi)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row3` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row3` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row3`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row3","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row3","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Rotation of the Foata word exchanges the fixed endpoints under the inverse Foata map. The outgoing edge N to 1 is present exactly when the word contains adjacent N, 1 at sizes above one. The last canonical cycle starts at N and either continues with its image or is a terminal singleton. Reverse complementation preserves that ordered adjacent pair. At size one K is constant. The outer complement exchanges the last fixed-point indicator with K.

**Theorem 1.8 (Rotation–reversal).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = (A\left(\pi\right) + K\left(\pi\right)) - (A\left((R \circ F^{-1} \circ Q^{2} \circ F)(\pi)\right) + K\left((R \circ F^{-1} \circ Q^{2} \circ F)(\pi)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row4` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row4` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row4`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row4","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row4","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Reverse complementation preserves the N to 1 indicator through Foata, and exchanges the fixed endpoints. The outer reversal exchanges the first fixed-point indicator with K.

**Theorem 1.9 (Rotated inverse–inversion).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = A\left(\pi\right) - A\left((I \circ F^{-1} \circ D \circ F)(\pi)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row7` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row7` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row7` and `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row7_alternate`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row7","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row7","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row7","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row7_alternate","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Inversion preserves both fixed endpoints. Rotation of the inverted word exchanges them, and the Foata bijection preserves the two corresponding endpoint conditions.

**Theorem 1.10 (Rotated inverse–inversion, alternate function).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = (-B\left(\pi\right)) - (-B\left((I \circ F^{-1} \circ D \circ F)(\pi)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row7_alternate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The same action exchanges both endpoint indicators, so the negative of the last indicator also gives the signed difference in the caption.

**Theorem 1.11 (Complement–rotation).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = (-B\left(\pi\right) - E\left(\pi\right)) - (-B\left((Q^{2} \circ F^{-1} \circ C \circ F)(\pi)\right) - E\left((Q^{2} \circ F^{-1} \circ C \circ F)(\pi)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row8` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row8` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row8`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row8","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row8","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The Foata word starts with N exactly when there is one cycle. Complement exchanges the first-letter conditions for 1 and N. The outer rotation sends the first fixed-point condition to the last and preserves the cycle count by conjugation.

**Theorem 1.12 (Reversal–rotation).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = (A\left(\pi\right) + E\left(\pi\right)) - (A\left((Q^{2} \circ F^{-1} \circ R \circ F)(\pi)\right) + E\left((Q^{2} \circ F^{-1} \circ R \circ F)(\pi)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row9` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row9` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row9`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row9","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row9","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Reversal interchanges starting and ending with N. Ending with N corresponds to fixing N, and starting with N corresponds to one cycle. The outer rotation sends the last fixed-point condition to the first and preserves the cycle count by conjugation.

Summing each pointwise identity around an orbit cancels the two contributions from the telescoping function. The orbit average of the difference of fixed-point indicators is zero.

## References

- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.antidiagonal`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.cycleCount`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.foatic`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.lastToFirst`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.oneCycle`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.rotation`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row3`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row4`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row7`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row7_alternate`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row8`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour.table4_row9`
- Dependency: [D5/S3/Combinatorics/FundamentalBijection/MaoFoatic](MaoFoatic.md)
