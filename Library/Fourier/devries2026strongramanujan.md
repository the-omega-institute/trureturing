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
