---
bibkey: hakimoglubrown2026cubicfricke
authors: Cetin Hakimoglu-Brown
year: 2026
title: A Fricke transformation for cubic-residue eta products of level 13
doi: null
url: https://arxiv.org/abs/2609.06804v1
claim: Theorem 1.1 gives the Fricke matrix at level 13. Proposition 7.1 transforms each of the three normalized reciprocal products at every cubic-residue prime.
strata_touched: []
license: citation-only
triage: anchor
---

# Fricke closure of the cubic-residue eta products

For a prime \(p\equiv1\pmod3\), write \(m=(p-1)/6\).
Let \(C_j\) be the three cosets of the cubic residues and \(G_j\)
their normalized reciprocal products in §7. The span of the
three \(G_j\) is invariant under \(\tau\mapsto-1/(p\tau)\) exactly
at \(p=13\). Theorem 1.1 proves the level-13 direction and gives
the matrix in cubic Gaussian periods.
[Primary source](https://arxiv.org/abs/2609.06804v1)

Proposition 7.1 identifies the Fricke images with nonzero
multiples of \(q^{-m/12}U_j\), where
\[
U_j(q)=\prod_{n\ge1}\prod_{u\in C_j}(1-\zeta_p^u q^n)^{-1}.
\]
The first four coefficients of these three series have rank three
for every \(p\ne13\). Write \(a,b,c\) for the period of \(C_j\)
and its shifts by \(2\) and \(3\). The first two coefficient vectors
are \(1,a\). The third is \((a^2+b)/2+a\). Dependence of these
three forces \(b=-a^2+Ba+C\) with rational coefficients. The
trace and cubic Gauss norm give
\[
p=9\bigl((B+2/3)^2+(B+2/3)+1\bigr).
\]
The fourth coefficient vector is independent unless \(p\) is
27, 13 or 49, of which only 13 is prime.

If the span is invariant, each \(q^{m/12}G_j\) has initial order
\(k_j=m/12-e_j\) in the span of the \(U_j\). At any prime other
than 13 the rank calculation forces \(0\leq k_j\leq3\) and
\(k_j\in\mathbb Z\). Their sum is \(m/2\), so \(m\) is even and
\(p\leq109\). For every candidate other than 13 the Bernoulli
normalizations give some \(e_j>m/12\), excluding invariance.
[Proof, finite exclusions and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1162)
