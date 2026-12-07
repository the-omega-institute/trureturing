---
bibkey: devries2026strongramanujan
authors: Sjoerd de Vries
year: 2026
title: The strong Ramanujan bound for Drinfeld modular forms
doi: null
url: https://arxiv.org/abs/2610.14458v1
claim: Question 4.5 asks whether the rank-two Frobenius coefficient count in Theorem 4.3 is congruent to one modulo q.
strata_touched: []
license: citation-only
triage: anchor
---

# Exact rank-two Drinfeld Frobenius coefficient counts

Let \(P\in\mathbb F_q[T]\) be monic irreducible of degree \(d\),
let \(n\ge 1\), and set \(m=nd\), \(Q=q^m\), and
\(L=(Q-1)/(q-1)\). Fix \(\alpha\in\mathbb F_q\) and
\(\beta\in\mathbb F_q^\times\). Count the \(\mathbb F_Q\)-isomorphism
classes of rank-two Drinfeld modules with Frobenius polynomial
\(X^2-a(T)X+bP^n\) satisfying \(a(0)=\alpha\) and \(b=\beta\).
The count is \(1\) modulo \(q\) in every case, answering
de Vries's Question 4.5.
[Original question](https://arxiv.org/html/2610.14458v1#S4.Thmtheorem5)

For \(P=T\) the exact count is \(L\) if \(\alpha\ne0\).
If \(\alpha=0\), it is \(1\) for odd \(m\) and \(q+1\) for even \(m\).
For \(P\ne T\) the count depends on the factorization type of
\(f=X^2-\alpha X+\beta P(0)^n\) over \(\mathbb F_q\).

| Type of \(f\) | Odd \(m\) | Even \(m\) |
| --- | ---: | ---: |
| Two distinct roots | \(L\) | \(L\) |
| Irreducible | \((Q+1)/(q+1)\) | \((Q-1)/(q+1)+2\) |
| Repeated root | \((qQ-1)/(q^2-1)\) | \(q(Q-1)/(q^2-1)+1\) |

The rank-two Frobenius matrix of Lemma 2.6 specializes at \(T=0\)
to an arbitrary invertible companion matrix \(J\) when \(P\ne T\).
The norm product \(J\sigma(J)\cdots\sigma^{m-1}(J)\), for
\(\sigma(x)=x^q\), has characteristic polynomial \(f\). Lang's theorem
identifies the twisted conjugacy classes over \(\mathbb F_Q\) with the
ordinary conjugacy classes over \(\mathbb F_q\). If a descended class
has centralizer \(Z\) and fixes \(r\) rational lines, the corresponding
semilinear operator fixes \(r\) lines over \(\mathbb F_Q\). Counting
vectors \(v\) for which \((v,J\sigma(v))\) is a basis gives
\((Q-1)(Q+1-r)/|Z|\) companion matrices in that class.

The Drinfeld isomorphism action has orbit size \(L\), except for
\(g=0\) and even \(m\), where it is \(L/(q+1)\).
In this exception the companion is antidiagonal and its norm has
diagonal entries \(z,z^q\) with \(z\) a norm to \(\mathbb F_{q^2}\).
The norm fibers give the correction in the even column. For \(P=T\)
the matrix product is triangular and ordinary field norms give
the counts directly. Every displayed denominator is coprime to \(q\).
[Lang's theorem](https://doi.org/10.2307/2372673)
· [Full proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1212)

## Companion fibers and Drinfeld counts in every rank

For \(E=\mathbb F_{q^m}\) and \(\sigma(x)=x^q\), fix any monic
\(f\in\mathbb F_q[X]\) of degree \(r\). The number of \(r\times r\)
companion matrices \(J\) over \(E\) with
\(\operatorname{charpoly}(J\sigma(J)\cdots\sigma^{m-1}(J))=f\)
is \(1\) modulo \(q\).

For an invertible companion, Lang descent identifies its invariant
\(E\)-subspace lattice with the invariant \(\mathbb F_q\)-subspace
lattice of the descended linear map. On one primary component,
write \(s=q^{\deg\pi}\) and let \(\lambda\) be the partition recording
the cyclic block lengths for the irreducible factor \(\pi\).
Cyclic vectors avoid all maximal invariant subspaces. Möbius
inversion in the subspace lattice of the semisimple quotient gives
their number. Dividing by the centralizer order yields a power
\(s^D\) times a quotient of factors each of the form \(s^j-1\).
If \(c_i=\lambda'_i\) and \(c_1\le m\), the exponent is
\[
 D=\sum_{i\ge2}(m-c_{i-1})c_i .
\]
Exactly one partition has \(D=0\), with columns of height \(m\)
followed by at most one shorter column. Its quotient is \(1\)
modulo \(s\). The other partitions contribute multiples of \(s\),
and no cyclic vector exists for \(c_1>m\). For a singular
companion the nilpotent Fitting summand is a single cyclic block.
Its centralizer acts freely and transitively on its cyclic vectors,
so the same congruence follows from the invertible summand.

This gives the corresponding result for Drinfeld modules of every
rank \(r\). Fix the determinant unit \(\beta\) and any specialized
Frobenius polynomial with constant term \((-1)^r\beta P(0)^n\).
For \(P\ne T\), this fixes one companion fiber. For \(P=T\),
the specialized Anderson motive has a zero first row and a lower
rank companion block. The leading Drinfeld coefficient ranges
over a fixed norm fiber. Each scalar model orbit has size
\((q^m-1)/(q^u-1)\) for some \(u\mid m\), which is \(1\)
modulo \(q\). Consequently the isomorphism-class count is
\(1\) modulo \(q\) for every admissible specialized polynomial.
[Anderson motive and characteristic polynomial](https://arxiv.org/html/2307.02879v4#S2.Thmtheo8)
· [Full arbitrary-rank proof](https://github.com/the-omega-institute/trureturing-requests/issues/1212#issuecomment-7334104973)
