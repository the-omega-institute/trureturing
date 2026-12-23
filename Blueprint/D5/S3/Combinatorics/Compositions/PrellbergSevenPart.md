# Prellberg’s Gaussian quotient for seven-part compositions

## Abstract

Saturated cut ribbons realize the Gaussian quotient for seven ordered positive parts.

**Definition 1.1 (Ordered positive compositions).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Composition`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Composition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier with k cuts is the set of ordered (k+1)-tuples of positive natural parts whose sum is n. Write P(n) for the case k=6.

**Definition 1.2 (Cut tuples).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Point`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Point` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cut lattice consists of weakly increasing k-tuples with entries in [0,L]. Rank is the sum of the entries.

**Definition 1.3 (The cut equivalence).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.compositionEquiv`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.compositionEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The i-th cut is the sum of the first i parts minus i. The inverse adjoins the endpoints 0 and L=n−(k+1), takes successive differences, and adds one to each difference. Thus the sum of the adjusted partial sums is the cut rank.

**Definition 1.4 (Residual ribbon anchors).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Anchor`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Anchor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each residual ribbon is indexed by its first vertex. The classifier chooses the least occupied positive block and keeps every inactive cut fixed.

**Definition 1.5 (Correction chain and residual ribbons).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.partitionEquiv`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.partitionEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For L≥7 divisible by seven, divide the positive alphabet into blocks of seven consecutive values. Subtract the selected block's least value from its active cuts and read them in coordinate order. The resulting weakly increasing tuple lies in T(k,6), where k is the number of active cuts and T(a,b) consists of a weakly increasing entries in [0,b].

The two nontrivial base tables are T(2,5) and T(3,4). Transpose their Ferrers diagrams and the one-row base to obtain the other base rectangles. On a larger rectangle, split according to whether its last entry reaches the upper bound. The two inclusions preserve consecutive ranks and unit coordinate steps. Translating a local ribbon back preserves its active positions, block indices, inactive cuts and rank differences, so every vertex selects the same ribbon.

The correction chain runs along (0,0,0,0,0,t) for 0≤t≤L, then along (0,0,0,0,s,L) for 1≤s≤7. The tail keeps its last cut fixed in either a higher block or the top slice of T(2,6) when L=7. With the origin, these whole ribbons form a chain of ranks 0 through L+7. The remaining vertices correspond bijectively to a residual anchor and a position from zero through six.

**Definition 1.6 (The exponent on each composition).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.statistic`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.statistic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Put C=n+1. A correction vertex of rank j receives exponent 7j. A residual vertex of rank r+j on a ribbon starting at rank r receives exponent r+Cj.

**Definition 1.7 (The generating polynomial).**

$$\forall n \in Nat,\; A\left(n\right)=\sum_{a\in P\left(n\right)}q^{s\left(a\right)}$$

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.compositionPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the monomials over all of P(n) in the integer polynomial ring.

**Theorem 1.8 (The cross-multiplied Gaussian identity and its denominator).**

$$\forall n \in Nat,\; \left(14 \le n \land 7 \mid n\right) \Rightarrow S\left(7, 1\right)\,(\sum_{a\in P\left(n\right)}q^{s\left(a\right)})=G\left(n-1, 6\right)\,S\left(7, n+1\right) \land S\left(7, 1\right)\neq0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.composition_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n≥14 divisible by seven this is the seven-part noncoprime slice of Thomas Prellberg’s Problem 2 in §5 of A positivity conjecture of Prellberg and Stanton, arXiv:2610.26878v1. The Möbius correction is G(n/7−1,0)=1. The denominator S(7,1) has constant term one.

Write S(r,d) for the sum of q^(jd) over 0≤j<r. The theorem `D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle.gauss_rectangle` enumerates the reversed cut tuples by rank. If H sums the rank monomials of residual anchors, the rank polynomial is S(C,1)+S(7,1)H and the statistic polynomial is S(C,7)+S(7,C)H. The geometric-series identity `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step` gives S(7,1)S(C,7)=S(C,1)S(7,C) and hence the stated cross multiplication.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Anchor`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Composition`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.Point`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.compositionEquiv`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.compositionPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.composition_identity`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.partitionEquiv`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSevenPart.statistic`
- Truth anchor: `D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle.gauss_rectangle`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergFourPart](PrellbergFourPart.md)
