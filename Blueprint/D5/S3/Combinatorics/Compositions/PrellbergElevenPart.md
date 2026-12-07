# Prellberg’s Gaussian quotient for eleven-part compositions

## Abstract

Strict cut ribbons give a direct statistic for the eleven-part Gaussian quotient.

**Definition 1.1 (Strict cuts).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.StrictCuts`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.StrictCuts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A cut tuple contains ten distinct values in increasing order from zero through n−2. Its rank is the sum of the cuts minus 45.

**Definition 1.2 (Ordered compositions and their cuts).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.compositionStrictCuts`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.compositionStrictCuts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write P(n) for the ordered positive compositions of n into eleven parts. For each of the first ten prefixes, subtract one from its sum to get the corresponding strict cut. Adjacent differences after adjoining the endpoints −1 and n−1 recover the parts.

**Definition 1.3 (Correction vertices and residual ribbons).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.partitionEquiv`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.partitionEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial interval contains the ten cuts 0 through 9. The remaining alphabet consists of consecutive blocks of eleven. The first occupied full block and the cuts outside it are fixed throughout each local ribbon. Subtracting the block's lower endpoint gives a proper nonempty subset of the eleven local positions. Translating back adds the same amount to the cut sum at every phase. The local partition is supplied by `D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.localRibbon`. The cut partition uses its membership, length, validity and stability laws. The weight comparison uses its consecutive ranks.

The correction starts with the all-remainder tuple and the ribbons with initial cuts 0 through 8. Together they cover ranks 0 through n−11. For n≥33 the last correction ribbon fixes cuts 0 through 7 and n−3, and varies a single cut in the first full block. For n=22 the last correction ribbon fixes cuts 0 through 7 and varies two cuts in the only full block along the path from (10,19) to (19,20). In both cases the last ribbon covers ranks n−10 through n. Every other tuple has a unique residual ribbon and phase.

**Definition 1.4 (The exponent rule).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.statistic`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.statistic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Put C=n+1. A correction vertex of rank j receives exponent 11j. A residual vertex of rank r+j on a ribbon with initial rank r receives exponent r+Cj. The rule uses the input cuts, the rank test for correction membership and a lookup within the selected block.

**Definition 1.5 (The generating polynomial).**

$$\forall n \in Nat,\; A\left(n\right)=\sum_{a\in P\left(n\right)}q^{s\left(a\right)}$$

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.compositionPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the monomials over P(n) in the integer polynomial ring.

**Theorem 1.6 (The cross-multiplied Gaussian identity).**

$$\forall n \in Nat,\; \left(22 \le n \land 11 \mid n\right) \Rightarrow S\left(11, 1\right)\,(\sum_{a\in P\left(n\right)}q^{s\left(a\right)})=G\left(n-1, 10\right)\,S\left(11, n+1\right) \land S\left(11, 1\right)\neq0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.composition_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the noncoprime eleven-part case of Thomas Prellberg’s Problem 2 in §5 of A positivity conjecture of Prellberg and Stanton, arXiv:2610.26878v1. The odd part count lies outside the exceptional pairs of Theorem 1. The paper's Möbius correction equals one because its degree index is zero.

Write G(N,k) for the Gaussian polynomial and let S(r,d) sum q^(jd) for 0≤j<r. The theorem `D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle.gauss_rectangle` enumerates the cut ranks. If W sums q^r over the residual starting ranks, the rank polynomial is S(C,1)+S(11,1)W and the statistic polynomial is S(C,11)+S(11,C)W. Applying `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step` gives S(11,1)S(C,11)=S(C,1)S(11,C). The denominator S(11,1) has constant term one.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.StrictCuts`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.compositionPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.compositionStrictCuts`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.composition_identity`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.partitionEquiv`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPart.statistic`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons.localRibbon`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step`
- Truth anchor: `D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle.gauss_rectangle`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergElevenPartRibbons](PrellbergElevenPartRibbons.md)
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSevenPart](PrellbergSevenPart.md)
