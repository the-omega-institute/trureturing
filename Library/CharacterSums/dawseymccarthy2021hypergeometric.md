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

## Case 14 and the Dickson-coordinate sign

For every prime \(p\equiv1\pmod{10}\) and every order-ten
character \(A\), the row-14 value in Definition 1 satisfies
\[
 a_p(20.3.d.a)
 =S_{10}(p)\,{}_3F_3[\phi,A,A^{-1};\varepsilon,\varepsilon,\varepsilon\mid 1]_p,
 \qquad \phi=A^5 .
\]
Both sides vanish for \(p\equiv11\pmod{20}\). For
\(p\equiv1\pmod{20}\), write \(p=x^2+y^2\) with \(x\) odd
and \(y\) even. The sign is \(-1\) precisely when \(5\mid x\),
equivalently when \(4\mid a\) for the Dickson coordinate
\(a\equiv4\pmod 5\) in the original statement.
[Original statement](https://arxiv.org/html/2101.06303v1#Ch0.T2)

Gauss–Jacobi orthogonality and a Legendre substitution
give inert-prime cancellation and express the split value
as the trace of the square of \(J(B,\phi)\), where
\(B^2=A\). Reduction at each prime above \(p\) identifies the
ideal of this Jacobi sum. Its generator differs from the
principal generator in \(\mathbb Q(\sqrt{-5})\) by a fourth
root of unity. Reduction modulo \(1-\zeta_5\) identifies
the square of that unit from the Gaussian representation
of \(p\). The infinity-type-two Hecke character gives the
CM coefficient.

Greene’s Theorem 4.38(ii), Berndt–Evans’s Theorem 3.34
and Corollary 3.35, and Evans’s equations (16)–(17)
also supply the Jacobi evaluation and parity comparison.
[Greene](https://doi.org/10.1090/S0002-9947-1987-0879564-8)
· [Berndt–Evans](https://doi.org/10.1016/0022-314X(79)90008-8)
· [Evans](https://doi.org/10.1017/S1446788700015731)

The Dickson-coordinate parity is obtained from the
quadratic-character product over inverse pairs in a
subgroup of order \((p-1)/10\). Quartic reciprocity at both
Gaussian primes above five identifies it with the same
Gaussian sign. Exact checks were replayed independently
for all four characters at 31 primes and for the split
sign at 152 primes.
[Full proof, checker and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1195)

## Case 15 and the discriminant −24 CM coefficient

Let \(p\equiv1\pmod{12}\) be prime, let \(A\) have exact order
twelve, and set \(\phi=A^6\). The row in Definition 1 has no
additional sign:
\[
 {}_3F_3[\phi,A,A^{-1};\varepsilon,\varepsilon,\varepsilon\mid1]_p
 =a_p(24.3.h.a).
\]
Both sides are zero for \(p\equiv13\pmod{24}\). For
\(p\equiv1\pmod{24}\), write \(p=x^2+6y^2\). Their common
value is \(2(x^2-6y^2)\).
[Original statement and normalization](https://arxiv.org/html/2101.06303v1#Ch0.T2)

The Gauss–Jacobi and Legendre substitutions of Case 14 give
cancellation under \(t\mapsto-t\) in the inert class. In the
split class an order-24 lift \(B^2=A\) expresses the value as
\(J(B,\phi)^2+\overline{J(B,\phi)}^2\).
Reduction of the Jacobi sum at the eight primes above \(p\) in
\(\mathbb Q(\zeta_{24})\) identifies exactly the four primes
lying over one prime of \(\mathbb Q(\sqrt{-6})\).
The nonprincipal reduced form \(2x^2+3y^2\) cannot represent
\(p\equiv1\pmod3\). Hence this prime is principal, with a
generator \(\alpha=x+y\sqrt{-6}\). The Jacobi sum divided by
\(\alpha\) is a root of unity fixed by the eleventh-power
automorphism, so it is \(\pm1\).
[Greene, Theorem 4.38(i)](https://doi.org/10.1090/S0002-9947-1987-0879564-8)
· [Berndt–Evans, Theorems 2.3 and 3.22](https://doi.org/10.1016/0022-314X(79)90008-8)

The conductor-one Hecke character of infinity type two sends
a principal ideal \((\alpha)\) to \(\alpha^2\). Its value
\(-2\) on the ramified prime above two selects \(24.3.h.a\)
from the two level-24 CM forms of this type and gives value
\(3\) at the ramified prime above three.
[LMFDB coefficient data](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/24/3/h/a/)

The formalization request gives the direct proof and an independent
derivation. Exact replay compares the CM theta series through
degree 1000, the finite-field sums for all four order-twelve
characters at 36 primes, and the Jacobi ideal and trace identities
for all eight lifts at 143 primes.
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1199)
· [Checker and exact replay](https://github.com/the-omega-institute/trureturing-requests/issues/1199#issuecomment-7329411337)
