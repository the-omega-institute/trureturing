---
bibkey: dawseymccarthy2021hypergeometric
authors: Madeline Locus Dawsey and Dermot McCarthy
year: 2021
title: "Hypergeometric Functions over Finite Fields and Modular Forms: A Survey and New Conjectures"
doi: null
url: https://arxiv.org/abs/2101.06303v1
claim: Table 2 Case 13 conjectures that the normalized quintic hypergeometric value equals the coefficient of newform orbit 25.3.c.a for every prime split modulo 5.
strata_touched: []
license: citation-only
triage: anchor
---

# The quintic hypergeometric identity at level 25

For every prime \(p\equiv1\pmod5\) and every order-five
character \(\rho\) of \(\mathbb F_p^\times\), the Dawsey–McCarthy
normalized value \({}_3F_2(\rho,\rho,\rho^{-1};\varepsilon,\varepsilon;1)\)
equals \(a_p(f)\) for the newform orbit \(25.3.c.a\).
This is Case 13 of Table 2.
[Statement and normalization](https://arxiv.org/abs/2101.06303v1)

Gauss–Jacobi orthogonality expresses the value as a quintic
character sum over pairs of distinct points \(x,z\) outside
\(\{0,1\}\). The rational function being evaluated is
\[
F(x,z)=\frac{x(x-z)}{z(1-x)(1-z)}.
\]
The fiber \(F=t\) has \(\#E_{1/t}(\mathbb F_p)-5\) points, where
\(E_b\) is the Tate normal form with marked point \(P=(0,0)\) of
order five. The identity becomes the negative weighted sum of
the elliptic traces, including the traces at the rational nodal
fibers. The change of variables
\((x,z)\mapsto(z/(z-x),1/(1-x))\) replaces \(F\) by \(-1/F\),
so the sums for \(\rho\) and \(\rho^{-1}\) agree.

The degree-five cover of \(Y_1(5)\) that remembers a cyclic
25-subgroup extending \(P\) is \(u^5=b\). An arithmetic proof
uses the normalized Miller function
\[
M(x,y)=\frac{y^2(y-bx)}{(x-b)^2},\qquad M(-P)=b.
\]
Pulling its divisor back by \([5]\) and taking the fifth root
gives a function defined over \(\mathbb Q(b)\). Translation by
\(P\) preserves it since the translation ratio is a fifth root
of unity in \(\mathbb Q(b)\). The quotient and the Kummer
cover are finite étale over the same normal integral open
Tate parameter line, so the identification holds in every
characteristic prime to five.
[Pribanić, Proposition 3.1 and Example 3.4](https://arxiv.org/abs/2210.12840v2)

On the compactified cover, the \(\rho\)-eigenspace of parabolic
cohomology has dimension two. The twist has zero invariant
stalks at the two width-five cusps and rank-one invariant
stalks at the other two cusps. The trace formula gives
\({}_3F_2\) as its geometric-Frobenius trace. The full space
comes from the four conjugates of \(25.3.c.a\).
An exact Sturm comparison at level 625 through degree 187
gives their inner twists and hence their common Frobenius
polynomial \(X^2-a_p(f)X+p^2\) at split primes. Duality pairs the
\(\rho\) and \(\rho^{-1}\) eigenspaces with reciprocal
Frobenius roots. Equality of traces from the explicit
five-point transformation forces one copy of each root in
each two-dimensional eigenspace.
[Deligne](https://doi.org/10.1007/BFb0058810) · [LMFDB coefficients](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/25/3/c/a/)

The full arithmetic proof and coefficient checker are in
the formalization request. Grove's results for the \(v=3\)
cases and the explicit hypergeometric-modularity proof for
Case 3 concern other rows of Table 2.
[Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1167)
· [Grove](https://arxiv.org/abs/2507.19971v2)
· [EHMM I, Proposition 6.1](https://arxiv.org/abs/2404.00711)
