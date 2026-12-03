---
bibkey: hansenzhang2015matrixentropies
authors: Frank Hansen and Zhihua Zhang
year: 2015
title: Characterisation of Matrix Entropies
doi: 10.1007/s11005-015-0784-8
url: https://arxiv.org/abs/1402.2118v3
claim: The conjecture after Proposition 1.4 asks whether the generators supplied by Theorem 1.3 exhaust the matrix entropy class.
strata_touched: []
license: citation-only
triage: anchor
---

# Matrix entropy beyond the Hansen–Zhang sufficient class

In Definition 1.1 a matrix entropy generator has operator-concave
inverse Fréchet derivative \(A\mapsto(D\varphi'(A))^{-1}\) in every
matrix dimension. Theorem 1.3 establishes membership when
\(\varphi''\) is positive, decreasing, and operator convex. The
conjecture after Proposition 1.4 asks whether this construction
exhausts the class. Wang–Gohari still state it in Example 1 of their
2026 preprint.
[Hansen–Zhang, Definition 1.1 and Theorem 1.3](https://arxiv.org/abs/1402.2118v3)
[Wang–Gohari, Example 1](https://arxiv.org/abs/2610.29576v1)

For \(a,b>0\) and \(c\ge0\), the function
\(\varphi(t)=at^2/2-c\log(t+b)\) belongs to the matrix entropy
class exactly when \(c\le3ab^2\). Every \(c>0\) in this range
refutes exhaustion. Its second derivative
\(a+c(t+b)^{-2}\) has a negative midpoint Jensen gap on explicit
real symmetric positive definite \(2\times2\) matrices. The
quadratic form of that gap against \((-1,3)\) is
\(-c/(6480b^2)\).

To prove membership put \(S=A+bI\), \(Q=L_SR_S\) on Hilbert–Schmidt
space, and \(\delta=c/a\). Then
\((D\varphi'(A))^{-1}=a^{-1}(I-\delta(Q+\delta I)^{-1})\).
Along a Hermitian direction \(H\), the two products
\(P=L_HR_S\) and \(T=L_SR_H\) satisfy
\(PQ^{-1}T=TQ^{-1}P=L_HR_H\). This gives a positive square for the
resolvent curvature when \(\delta\le3b^2\). At larger \(c\), the
scalar inverse derivative is strictly convex sufficiently
close to zero. This proves the sharp threshold.

The same operator calculation applies to bounded positive
elements on \(L^2\) of any finite tracial von Neumann algebra.
Its trace Bregman divergence is jointly convex in the same range,
including positive semidefinite inputs. The argument uses the
variational formula for a positive inverse quadratic form and
integration along the segment between the two inputs.

Block-compression strong subadditivity and Bregman compression
monotonicity already cover the generator family. The sharp
inverse-Fréchet concavity threshold supplies the matrix entropy
classification for the family.
[Audenaert–Hiai–Petz, Theorem 4.1](https://arxiv.org/abs/1007.4626)
[Lewin–Sabin, Theorem 1](https://arxiv.org/abs/1309.4046)
[Complete proof and Lean formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1219)
