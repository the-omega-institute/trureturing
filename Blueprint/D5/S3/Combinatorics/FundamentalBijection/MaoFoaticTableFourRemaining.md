# Mao's remaining telescoping identities for inversion and rotation

## Abstract

Five pointwise telescoping identities from Mao's Table 4, together with the alternate potentials in its caption.

For every positive paper size N, Lean uses Fin (n + 1) with N = n + 1. Each paper label is its Lean index plus one. The canonical Foata map F begins each cycle at its maximum and concatenates all cycles, including fixed points, in increasing order of their maxima. Its inverse cuts the word at left-to-right maxima.

Write I for permutation inversion, J for label reversal, Q for the rotation Q squared in the paper, and D for Q after I. A and B are the first and last fixed-point indicators.

**Definition 1.1 (Rotation of a permutation).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotation`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotation` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Q sends a permutation p to J composed with p composed with J. In one-line notation this reverses positions and complements values.

**Definition 1.2 (Reflection across the other diagonal).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.dihedral`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.dihedral` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

D applies permutation inversion and then Q.

**Definition 1.3 (Inverting the Foata word).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.conjugatedInversion`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.conjugatedInversion` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

V applies F, then I, then the inverse of F.

**Definition 1.4 (Rotating the Foata word).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.conjugatedRotation`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.conjugatedRotation` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

U applies F, then Q, then the inverse of F.

**Definition 1.5 (The inversion–dihedral Foatic action).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.inversionDihedral`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.inversionDihedral` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

T6 applies V followed by D.

**Definition 1.6 (The rotation–inversion Foatic action).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotationInversion`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotationInversion` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

T10 and T12 apply U followed by I.

**Definition 1.7 (The rotation–rotation Foatic action).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotationRotation`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotationRotation` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

T11 and T13 apply U followed by Q.

**Definition 1.8 (Counting a predicate on positions).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.pointCount`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.pointCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Count the positions satisfying the decidable predicate as an integer. This is the sum of its integer indicators.

**Definition 1.9 (Strict excedances).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.excedances`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.excedances` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

E counts positions i with i less than p(i).

**Definition 1.10 (Weak excedances).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.weakExcedances`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.weakExcedances` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

W counts positions i with i at most p(i).

**Definition 1.11 (Strict antiexcedances).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.deficiencies`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.deficiencies` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

H counts positions i with p(i) less than i.

**Definition 1.12 (Left-to-right maximum predicate).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.IsLeftMaximum`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.IsLeftMaximum` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

At position i, every earlier position j has p(j) strictly less than p(i).

**Definition 1.13 (Right-to-left minimum predicate).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.IsRightMinimum`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.IsRightMinimum` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

At position i, every later position j has p(j) strictly greater than p(i).

**Definition 1.14 (Left-to-right maxima).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.leftMaxima`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.leftMaxima` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

L counts positions satisfying the left-to-right maximum predicate.

**Definition 1.15 (Right-to-left minima).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rightMinima`

*Formalization.* `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rightMinima` (`✓ std3`).

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

M counts positions satisfying the right-to-left minimum predicate.

**Theorem 1.16 (Antiexcedances under Foata-conjugated rotation).**

$$\forall N \ge 1, \forall \pi \in S_{N}, H\left(U\left(\pi\right)\right) = H\left(\pi\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.deficiencies_conjugatedRotation` (`✓ std3`). ∎

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Mao Lemma 5.2 identifies antiexcedances with descents of the canonical Foata word. At the end of a cycle, the closing edge returns to its maximum, while the next block starts at a larger maximum. Hence the descending adjacent pairs are precisely the strict descending graph edges. Reverse-complement sends each descending edge (a,b) to (J(b),J(a)), giving a bijection.

**Theorem 1.17 (Right-to-left minima under Foata-conjugated rotation).**

$$\forall N \ge 1, \forall \pi \in S_{N}, M\left(U\left(\pi\right)\right) = M\left(\pi\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rightMinima_conjugatedRotation` (`✓ std3`). ∎

*Citation.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

This is Mao Proposition 5.8 applied to the canonical word. A right-to-left minimum lies on or below the diagonal by cardinality. A strict minimum remains a minimum at its reflected edge, since any obstructing graph point would also be a descending edge and would reflect back to an obstruction. A diagonal minimum is a fixed point whose canonical word has all smaller labels before it and all larger labels after it. Reverse-complement preserves this property at its reflected label. Together these give a bijection of minima.

**Theorem 1.18 (Table 4 row 6, inversion–dihedral).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = A\left(\pi\right) - A\left(\left(T_{6}\right)\left(\pi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row6` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6` and `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6_caption`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row6","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row6","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6_caption","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The canonical word begins with label 1 exactly when its permutation fixes 1 and ends with N exactly when it fixes N. Word inversion preserves these endpoint conditions. D exchanges the two endpoints, so A(T6(p)) = B(p).

**Theorem 1.19 (Table 4 caption, alternate potential for row 6).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = -B\left(\pi\right) - (-B\left(\left(T_{6}\right)\left(\pi\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6_caption` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

The same endpoint exchange also gives B(T6(p)) = A(p), yielding the potential negative B.

**Theorem 1.20 (Table 4 caption, alternate potential for row 5).**

$$\forall N \ge 1, \forall \pi \in S_{N}, A\left(\pi\right) - B\left(\pi\right) = -B\left(\pi\right) - (-B\left(\left(T_{5}\right)\left(\pi\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row5_caption` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

For the existing inversion–rotation action T5, rotation after V gives B(T5(p)) = A(p). This verifies the caption's second potential for the already established row 5.

**Theorem 1.21 (Table 4 row 10, rotation–inversion).**

$$\forall N \ge 1, \forall \pi \in S_{N}, W\left(\pi\right) + E\left(\pi\right) = E\left(\pi\right) - E\left(\left(T_{10}\right)\left(\pi\right)\right) + N$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row10` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row10` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row10`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row10","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row10","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

By Mao Lemmas 5.1 and 5.2, E(I(U(p))) = H(U(p)) = H(p). Every position contributes to exactly one of H and W, so W(p) + H(p) = N.

**Theorem 1.22 (Table 4 row 11, rotation–rotation).**

$$\forall N \ge 1, \forall \pi \in S_{N}, W\left(\pi\right) + E\left(\pi\right) = E\left(\pi\right) - E\left(\left(T_{11}\right)\left(\pi\right)\right) + N$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row11` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row11` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row11`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row11","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row11","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

By Mao Lemmas 5.1 and 5.2, E(Q(U(p))) = H(U(p)) = H(p). The weak excedances and antiexcedances partition the positions, so W(p) + H(p) = N.

**Theorem 1.23 (Table 4 row 12, rotation–inversion).**

$$\forall N \ge 1, \forall \pi \in S_{N}, L\left(\pi\right) - M\left(\pi\right) = L\left(\pi\right) - L\left(\left(T_{12}\right)\left(\pi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row12` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row12` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row12`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row12","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row12","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Transposing the permutation graph exchanges right-to-left minima with left-to-right maxima. Mao Proposition 5.8 gives M(U(p)) = M(p), so L(I(U(p))) = M(p).

**Theorem 1.24 (Table 4 row 13, rotation–rotation).**

$$\forall N \ge 1, \forall \pi \in S_{N}, L\left(\pi\right) - M\left(\pi\right) = L\left(\pi\right) - L\left(\left(T_{13}\right)\left(\pi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row13` (`✓ std3`). ∎

*Resolves.* `Problems/mao-2026-foatic-table4-row13` (proved) by `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row13`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mao-2026-foatic-table4-row13","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row13","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter Mao (2026). *Foatic Homomesy*. URL: <https://arxiv.org/abs/2610.40882v1>.

*Commentary.*

Rotating the permutation graph exchanges right-to-left minima with left-to-right maxima. Mao Proposition 5.8 gives M(U(p)) = M(p), so L(Q(U(p))) = M(p).

Each equality holds pointwise at every positive size. Its differences telescope on every orbit. The averages are N for rows 10 and 11, and zero for rows 6, 12 and 13. The earlier Foatic literature establishes orbit averages. Table 4 asks for the displayed pointwise potentials.

## References

- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.IsLeftMaximum`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.IsRightMinimum`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.conjugatedInversion`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.conjugatedRotation`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.deficiencies`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.deficiencies_conjugatedRotation`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.dihedral`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.excedances`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.inversionDihedral`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.leftMaxima`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.pointCount`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rightMinima`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rightMinima_conjugatedRotation`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotation`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotationInversion`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.rotationRotation`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row10`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row11`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row12`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row13`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row5_caption`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row6_caption`
- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.weakExcedances`
- Dependency: [D5/S3/Combinatorics/FundamentalBijection/MaoFoaticRowFive](MaoFoaticRowFive.md)
