# Cyclic Dyck coordinates for thirteen slots

## Abstract

Thirteen-slot subsets have cyclic Dyck coordinates and a checked local Gaussian quotient.

**Definition 1.1 (Local cuts).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.Local`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.Local` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The increasing list of k occupied slots in 0 through 12 marks the east steps of a word with 13−k north steps.

**Definition 1.2 (Dyck representative and phase).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.orbitEquiv`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.orbitEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Give north steps height increment k and east steps increment k−13. For 1≤k≤12 the thirteen starting heights have distinct residues modulo thirteen. Cut the word at its minimum height and rotate. The phase is the inverse rotation, represented by an integer from zero through twelve. The finite check verifies both inverses on the full set of local cuts and representative-phase pairs.

**Definition 1.3 (Coarea and dinv).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.weight`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The column above an east step has height 13−k minus the number of north steps before that east step. Coarea counts all cells. A cell with arm A and leg L contributes to dinv when (13−k)A≤k(L+1) and kL<(13−k)(A+1). These are the conventions of Garsia, Leven, Wallach and Xin, arXiv:1501.00631v1, p. 20.

**Theorem 1.4 (Ordinary rank census).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.raw_weight_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.raw_weight_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the sum of the k least slots from the sum of the occupied slots. The monomials of these ranks sum to the Gaussian polynomial G(13,k). The degree lists are compared using evaluation at a radix greater than either list length. Successive remainders and quotients recover every coefficient without carries.

**Theorem 1.5 (Dyck weight census).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.dyck_weight_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.dyck_weight_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of q raised to coarea plus dinv over the representatives, multiplied by the thirteen-term geometric series, equals G(13,k). The check adds phases zero through twelve to each representative weight and compares the resulting degree multiset with the one built by q-Pascal.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.Local`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.dyck_weight_sum`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.orbitEquiv`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.raw_weight_sum`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.weight`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergFourPart](PrellbergFourPart.md)
