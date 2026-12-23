# Prellberg’s Gaussian quotient for four-part compositions

## Abstract

An explicit statistic realizes the Gaussian quotient for positive ordered quadruples with n≥12 divisible by four.

**Definition 1.1 (The positive ordered quadruples).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.Composition`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergFourPart.Composition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a natural n, P(n) consists of all ordered quadruples (a,b,c,d) of positive natural numbers with a+b+c+d=n. Each entry is at most n, so this is a finite set.

**Definition 1.2 (The exponent from the three cut positions).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.statistic`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergFourPart.statistic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write x=a−1, y=a+b−2, z=a+b+c−3 and L=n−4. Then 0≤x≤y≤z≤L. The inverse cut map is (x+1,y−x+1,z−y+1,n−3−z). Put H=L/2 and C=L+5.

For a correction vertex in chain i at position j starting from zero, assign exponent 2i+4j. Otherwise take the path selected by the residual classifier. If its initial rank is r and the rank of the vertex is r+j, assign exponent r+Cj.

**Definition 1.3 (The generating polynomial).**

$$A\left(n\right)=\sum_{p\in P\left(n\right)}q^{s\left(p\right)}$$

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergFourPart.compositionPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the integer polynomial ring with indeterminate q, sum q raised to the statistic over each ordered quadruple in P(n).

**Theorem 1.4 (The cross-multiplied Gaussian identity).**

$$(1+q+q^{2}+q^{3})\,(\sum_{p\in P\left(n\right)}q^{s\left(p\right)})=G\left(n-1, 3\right)\,(1+q^{n+1}+q^{2(n+1)}+q^{3(n+1)})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergFourPart.composition_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity holds in the integer polynomial ring for every natural n with n≥12 and 4 dividing n. Here G is the Gaussian binomial polynomial. The result covers the stated m=4 subfamily of Thomas Prellberg’s Problem 2 in Section 5 of A positivity conjecture of Prellberg and Stanton, arXiv:2610.26878v1.

A direct strip classifier gives the identity for every even n≥8 in `D5/S3/Combinatorics/Compositions/PrellbergFourPartEven.composition_identity`.

The cut bijection represents all compositions by lattice points. The Gaussian rectangle theorem gauss_rectangle enumerates these points by x+y+z using the decreasing triple (z,y,x). For each correction chain i, at positions 0≤j<C, its points are (j,i,i) when j≤i, (i,i,j) when i<j≤L, and (i,i+j−L,L) when L<j. The rank is 2i+j, and the correction position recovers i and j uniquely. The remaining points are covered by the saturated paths of the residual classifier. Their canonical start and rank offset give a bijection with the product of the set of starts and the four positions.

Write S(r,d) for the sum of q^(jd) over 0≤j<r. For a correction chain, the old rank polynomial is q^(2i)S(C,1) and the transported polynomial is q^(2i)S(C,4). For a residual path with initial rank r, the two polynomials are q^r S(4,1) and q^r S(4,C). The equality S(4,1)S(C,4)=S(C,1)S(4,C) follows from the geometric-series formula. Summing the cross-multiplied equalities over the disjoint covering proves the identity.

**Theorem 1.5 (Geometric series with step d).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural r and d, write S(r,d) for the sum of q^(jd) over 0≤j<r. Multiplying S(r,d) by q^d−1 gives q^(rd)−1 by telescoping.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.Composition`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.compositionPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.composition_identity`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.series_mul_step`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPart.statistic`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFourPartEven.composition_identity`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergFourPartClassifier](PrellbergFourPartClassifier.md)
- Dependency: [D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle](../CylindricPartition/LiUncuRectangle.md)
