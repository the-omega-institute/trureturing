# Prellberg’s Gaussian quotient for thirteen-part compositions

## Abstract

Cyclic Dyck representatives give a direct statistic for the thirteen-part Gaussian quotient.

**Definition 1.1 (Strict cuts).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.StrictCuts`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.StrictCuts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A cut tuple contains twelve distinct values in increasing order from zero through n−2. Its rank is the sum of the cuts minus 66.

**Definition 1.2 (Ordered compositions and their cuts).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.compositionStrictCuts`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.compositionStrictCuts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write P(n) for the ordered positive compositions of n into thirteen parts. For each of the first twelve prefixes, subtract one from its sum to get the corresponding strict cut. Adjacent differences after adjoining the endpoints −1 and n−1 recover the parts.

**Definition 1.3 (The exponent rule).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.statistic`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.statistic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial interval is 0 through 11, followed by full blocks of thirteen slots. If all cuts are initial, the exponent is zero. Otherwise fix the first occupied full block and the cuts outside it. Apply `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.orbitEquiv` to the k cuts in that block. Let b be the rank obtained by replacing those cuts with its k least slots, let h be the representative's weight, and let j be the phase. The exponent is b+h+(n+1)j in a residual orbit and 13(b+h+j) in a correction orbit.

The regular correction orbits fix cuts 0 through 10 and use one slot in each block. Their effective ranks b+h+j cover 1 through n−13. For n=26 the extra orbit fixes 0 through 9 and uses the two-cut representative at slots 6 and 12 of the first block. Its b and h are 4 and 10. For n≥39 it fixes 0 through 9 and n−3 and uses one slot in the first block, with b=n−12 and h=0. In both cases its effective ranks run from n−12 through n. The outside cuts or the occupancy distinguish the extra orbit from the regular ones.

**Definition 1.4 (The generating polynomial).**

$$\forall n \in Nat,\; A\left(n\right)=\sum_{a\in P\left(n\right)}q^{s\left(a\right)}$$

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.compositionPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the monomials over P(n) in the integer polynomial ring.

**Theorem 1.5 (The cross-multiplied Gaussian identity).**

$$\forall n \in Nat,\; \left(26 \le n \land 13 \mid n\right) \Rightarrow S\left(13, 1\right)\,(\sum_{a\in P\left(n\right)}q^{s\left(a\right)})=G\left(n-1, 12\right)\,S\left(13, n+1\right) \land S\left(13, 1\right)\neq0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.composition_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the noncoprime thirteen-part case of Thomas Prellberg’s Problem 2 in §5 of A positivity conjecture of Prellberg and Stanton, arXiv:2610.26878v1. The odd part count lies outside the exceptional pairs of Theorem 1. The paper's Möbius correction equals one because its degree index is zero.

Write G(N,k) for the Gaussian polynomial and let S(r,d) sum q^(jd) for 0≤j<r. The theorem `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.gauss_lattice` enumerates the cut ranks. With the first block and outside cuts fixed, the local census replaces raw ranks by b+h+j with the same multiplicities. Put C=n+1 and let W sum q^(b+h) over residual representatives. The full rank polynomial is S(C,1)+S(13,1)W and the statistic polynomial is S(C,13)+S(13,C)W. Applying `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step` gives S(13,1)S(C,13)=S(C,1)S(13,C). The denominator S(13,1) has constant term one.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.gauss_lattice`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.StrictCuts`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.compositionPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.compositionStrictCuts`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.composition_identity`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPart.statistic`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.orbitEquiv`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergElevenPart](PrellbergElevenPart.md)
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSevenPart](PrellbergSevenPart.md)
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck](PrellbergThirteenPartDyck.md)
