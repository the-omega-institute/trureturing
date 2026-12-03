---
bibkey: wuzou2026werner
authors: T. Wu and Q. Zou
year: 2026
title: Sharp Plücker Geometry for Three-Copy Werner Distillation
doi: null
url: https://arxiv.org/abs/2608.02647v1
claim: The crossed Gram criterion recasts the rank-two Werner endpoint inequality in terms of two orthonormal pairs, and the product-reference argument handles planes containing a fully product ray.
strata_touched: []
license: citation-only
triage: anchor
---

# Rank-two Werner endpoint partial-trace inequalities

For finite-dimensional complex tensor factors and unnormalized partial
traces, put
\[
Q_k(C)=\sum_{J\subseteq[k]}(-1/2)^{|J|}
           \|\operatorname{Tr}_J C\|_{\mathrm{HS}}^2.
\]
Nonnegativity on matrices of rank at most two is the endpoint
Werner-undistillability criterion. The two-copy case follows from
the sharp partial-trace inequality of Song–Chen and
Bharti–Gajjala–Haug. Recent Tomar preprints state the all-dimension
three-copy case and the all-dimension four-copy case with
\(\dim(\operatorname{ran} C+\operatorname{ran} C^*)\leq2\),
using computer-assisted proofs. The primary manuscripts' statements
and disclosed certificate scope were checked. Full certificate
replay remains outstanding. The unrestricted four-copy inequality
is the continuing target.
[Two-copy theorem](https://arxiv.org/abs/2607.24479)
· [Song–Chen](https://arxiv.org/abs/2607.23416)
· [Wu–Zou](https://arxiv.org/abs/2608.02647v1)
· [Tomar three-copy manuscript](https://mefyi.com/papers/werner-states-copies/)
· [Tomar common-plane manuscript](https://mefyi.com/papers/werner-endpoint-inequality/)

## Crossed pairing and a strict four-copy sector

Write \(R_k=\bigotimes_{i=1}^k(I-F_i/2)\), where \(F_i\)
exchanges the two copies of the local Hilbert space.
The polarized trace form on rank-one matrices satisfies
\[
B_k(|a\rangle\langle b|,|c\rangle\langle d|)
=\langle a\otimes d,R_k(c\otimes b)\rangle.
\]
For orthonormal range directions \(u,x\), compress \(R_k\) to the
two-plane with block entries \(A,L,L^*,D\).
Positivity of \(Q_k\) for every operator with range in that plane
is equivalent to \(D-LA^{-1}L^*\geq0\). The reversed order of
the cross blocks is essential. The tensor-product content of
Wu–Zou's Lemma 7.4 proves this for every copy count when the plane
contains a fully product ray. Its one-site co-Choi comparison
is a Hermitian contraction and hence survives arbitrary tensor powers.

For four factors with dimensions at least three, take
\(u=|0000\rangle\), \(x=(|1111\rangle+|2222\rangle)/\sqrt2\), and
\(U_0=[u,x]\). Every isometry \(U\) with
\(\|U-U_0\|_{\mathrm{op}}\leq 1/1296\) satisfies
\[
Q_4(C)\geq \|C\|_{\mathrm{HS}}^2/64
\quad\text{whenever }\operatorname{ran} C\subseteq\operatorname{ran} U.
\]
At \(U_0\), the switched Schur complement is diagonal and bounded
below by \(I/4\). Completing the square bounds the full crossed
compression below by \(I/32\). Its perturbation under a change of
frame by \(\varepsilon\) is at most \(81\varepsilon/4\).
This proves a dimension-independent region admitting range and
co-range planes with zero intersection, no fully product rays, and
three-dimensional local supports at all four sites.

## Failure of componentwise Hermitian reduction

The equality \(Q_k(C)=Q_k(\operatorname{Re} C)+Q_k(\operatorname{Im} C)\)
does not provide componentwise positivity for rank-two \(C\).
Take \(p=|0000\rangle\), \(q=|1000\rangle\), \(r=|2100\rangle\),
and \(C=|p+r\rangle\langle p-r|+|q\rangle\langle q|\).
Then \(C\) has rank two, its real part has inertia \((2,1)\), and
\[
Q_4(\operatorname{Re} C)=-3/16,\qquad
Q_4(\operatorname{Im} C)=1/2,\qquad Q_4(C)=5/16.
\]
The remaining comparison must preserve the dependence between
the two Hermitian components.

The analytic proofs and exact examples received independent
mathematical review. The reusable Lean starting points include
the unnormalized partial traces, the rank-sensitive Frobenius
estimate for arbitrary complex matrices, and partial-transpose
trace duality.
[Proofs, original-source scope, and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1343)
