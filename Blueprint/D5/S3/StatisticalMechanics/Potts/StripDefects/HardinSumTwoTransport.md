# Alternate-column transport and boundary counts

## Abstract

Literal sum-two defects in labelled HDA strips.

Lean indices n and k give height n+1 and width k+1. Colours are the three elements of Fin 3, with their natural values 0, 1 and 2. Each array is counted with its original labels.

The Name fields of R. H. Hardin's A269035 and A269052 specify exactly one and at most one sum-two bond, respectively. A269033 and A269050 are the width-six specializations. The first-row and first-column Formula fields give the recurrences. These entries are pinned by the OEIS data revision 49db7744e1fdbefbe376d1d018370c017d4c288b.

**Definition 1.1 (Horizontal bonds in a row).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.horizontal`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.horizontal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each j in Fin k, the ordered column pair is j.castSucc, j.succ.

**Definition 1.2 (Both diagonals across consecutive rows).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.diagonals`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.diagonals` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first coordinate indexes the earlier row. The second indexes the next row. Each horizontal column pair contributes both its original order and its reverse. The membership proof identifies precisely the forward bonds of stripGraph true.

**Definition 1.3 (Sum-two bonds in an array).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoDefects`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoDefects` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The row recursion counts in-row horizontal bonds and both diagonals between every pair of consecutive rows. Each bond contributes one exactly when its natural endpoint values sum to two.

**Definition 1.4 (Labelled arrays at an exact budget).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoCount`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Filter all arrays by equality of sumTwoDefects with the prescribed budget.

**Definition 1.5 (Labelled arrays with at most one defect).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoAtMostOne`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoAtMostOne` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Filter all arrays by the bound sumTwoDefects ≤ 1.

**Theorem 1.6 (Transport to equal-colour defects).**

$$\forall n: \operatorname{Nat}, (\forall k: \operatorname{Nat}, ((\forall d: \operatorname{Nat}, (\operatorname{sumTwoCount}\left(n, k, d\right) = \operatorname{DefectTransfer}.\operatorname{literalCount}\left(\operatorname{horizontal}\left(k\right), \operatorname{diagonals}\left(k\right), d, n + 1\right))) \land \operatorname{sumTwoAtMostOne}\left(n, k\right) = \operatorname{Nat}.\operatorname{card}\left(\operatorname{stripGraph}.\operatorname{Coloring}\left(\operatorname{true}, n, k, \operatorname{Fin}\left(3\right)\right)\right) + \operatorname{sumTwoCount}\left(n, k, 1\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At zero-based even columns the colour involution replaces a by 2−a. Every bond crosses column parity, so the same bond is sum-two before the flip exactly when its colours agree after the flip. The bijection preserves every exact budget. Zero equal-colour defects give the proper graph colourings, which contribute the budget-zero part of the at-most-one count.

**Theorem 1.7 (Width-one counts).**

$$\forall n: \operatorname{Nat}, (\operatorname{sumTwoCount}\left(n, 0, 1\right) = 0 \land \operatorname{sumTwoAtMostOne}\left(n, 0\right) = 3^{n + 1})$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.width_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A strip of width one has no HDA bonds. All 3^(n+1) arrays qualify for the at-most-one count, including the singleton boundary with counts zero and three.

**Theorem 1.8 (One-row closed forms).**

$$\forall k: \operatorname{Nat}, (\operatorname{sumTwoCount}\left(0, k + 1, 1\right) = 3 \cdot \left(k + 1\right) \cdot 2^{k} \land \operatorname{sumTwoAtMostOne}\left(0, k + 1\right) = 3 \cdot \left(k + 3\right) \cdot 2^{k})$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.one_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At width w≥2 the counts are 3(w−1)2^(w−2) and 3(w+1)2^(w−2). After the first colour, there is one next colour giving a sum of two and two next colours avoiding that sum.

**Theorem 1.9 (One-row recurrence).**

$$\forall k: \operatorname{Nat}, (\operatorname{sumTwoCount}\left(0, k + 2, 1\right) = 4 \cdot \operatorname{sumTwoCount}\left(0, k + 1, 1\right) - 4 \cdot \operatorname{sumTwoCount}\left(0, k, 1\right) \land \operatorname{sumTwoAtMostOne}\left(0, k + 2\right) = 4 \cdot \operatorname{sumTwoAtMostOne}\left(0, k + 1\right) - 4 \cdot \operatorname{sumTwoAtMostOne}\left(0, k\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.one_row_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each sequence and each width w≥3, the recurrence is s(w)=4s(w−1)−4s(w−2). The proof includes width three with the singleton boundary.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.diagonals`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.horizontal`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.one_row`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.one_row_recurrence`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoAtMostOne`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoCount`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.sumTwoDefects`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.transport`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport.width_one`
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/HardinThinGraphTransport](../../../Combinatorics/TraceAvoidingArrays/HardinThinGraphTransport.md)
- Dependency: [D5/S3/StatisticalMechanics/Potts/StripDefects/DefectTransfer](DefectTransfer.md)
