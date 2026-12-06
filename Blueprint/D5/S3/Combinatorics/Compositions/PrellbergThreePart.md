# Prellberg’s Gaussian quotient for three-part compositions

## Abstract

An explicit weight on positive ordered triples realizes the Gaussian quotient for totals n≥6 divisible by three.

**Definition 1.1 (The positive ordered triples).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThreePart.Composition`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThreePart.Composition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a natural n, P(n) consists of all ordered triples (a,b,c) of positive natural numbers with a+b+c=n. Each entry is at most n, so this is a finite set.

**Definition 1.2 (The exponent from the two cut positions).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergThreePart.statistic`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThreePart.statistic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write x=a−1, y=a+b−2, and L=n−3. Then 0≤x≤y≤L. For x=0 or for y=L and x≤3, the statistic is 3(x+y).

At every other point let u=3⌊(x−1)/3⌋+1, the first positive coordinate in the block containing x. If u+2≤y, the statistic is u+y+(x−u)(L+4). Otherwise it is 2u+(x+y−2u)(L+4). All quantities in the rule are natural numbers.

**Definition 1.3 (The generating polynomial).**

$$A\left(n\right)=\sum_{p\in P\left(n\right)}q^{s\left(p\right)}$$

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergThreePart.compositionPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the integer polynomial ring with indeterminate q, sum q raised to the statistic over each ordered triple in P(n).

**Theorem 1.4 (The cross-multiplied Gaussian identity).**

$$(1+q+q^{2})\,(\sum_{p\in P\left(n\right)}q^{s\left(p\right)})=G\left(n-1, 2\right)\,(1+q^{n+1}+q^{2(n+1)})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergThreePart.composition_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity holds in the integer polynomial ring for every natural n with n≥6 and 3 dividing n. Here G is the Gaussian binomial polynomial. The result answers the m=3, 3 dividing n subfamily of Thomas Prellberg’s Problem 2 in Section 5 of A positivity conjecture of Prellberg and Stanton, arXiv:2610.26878v1. The question for other noncoprime part counts remains open here.

The inverse cut map is (x+1,y−x+1,n−2−y), so every triangle point represents exactly one original composition. The Gaussian rectangle identity gauss_rectangle enumerates these points by x+y using the decreasing pair (y,x).

The axis (0,y) for 0≤y≤L and the three points (1,L),(2,L),(3,L) form a chain with one point of each weight from 0 through L+3. For any other point, u is the first coordinate in its positive block. If u+2≤y, the horizontal triple at height y has first coordinates u,u+1,u+2. If y≤u+1, the lower diagonal triple is (u,u),(u,u+1),(u+1,u+1). The boundary removes only the horizontal triple with u=1 and y=L. The classifier recovers each triple and the weight offset j in {0,1,2}, giving disjoint coverage. At n=6, the chain has seven points and the lower diagonal triple at u=1 supplies the other three.

Put C=L+4=n+1 and write S(r,d) for the sum of q^(id) over 0≤i<r. The chain replaces S(C,1) by S(C,3), and S(3,1)S(C,3)=S(C,1)S(3,C). A triple with initial weight w replaces q^w S(3,1) by q^w S(3,C). Summing the cross-multiplied equalities gives the stated identity.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThreePart.Composition`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThreePart.compositionPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThreePart.composition_identity`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergThreePart.statistic`
- Dependency: [D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle](../CylindricPartition/LiUncuRectangle.md)
