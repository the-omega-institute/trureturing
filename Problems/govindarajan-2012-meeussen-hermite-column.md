---
slug: govindarajan-2012-meeussen-hermite-column
bibkey: govindarajan2012higher
doi: 10.1016/j.jcta.2012.11.005
url: https://arxiv.org/abs/1203.4419v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Polynomial/HermiteSignedMode
---

# Meeussen’s first beta column

## Problem

The pinned preprint arXiv:1203.4419v1, printed p. 17 and PDF p. 18, states

> Conjecture 3.3 (Meeussen) \(\beta_{n,0}=H_n(\frac12)\),
> where \(H_n(x)\) is the n-th Hermite polynomial.

For natural m,r, let A_m(r) count finite coordinatewise lower ideals in
\(\mathbb N^r\) containing the origin and all labelled unit vectors, with
exactly m additional nodes. Equation (3.1), printed p. 16 and PDF p. 17,
defines the coefficients of the polynomial \(2^m m! A_m(r)\) by
\(\alpha_{m,z}=[r^{2m-z}]2^m m! A_m(r)\) for \(0\le z\le 2m\), with
zero extension beyond the row. Equation (3.4) defines

\[
\beta_{n,0} = \sum_{m=0}^{n}(-1)^{m+n}\binom{n}{m}\alpha_{m,n}.
\]

The target includes every natural n. The physicists Hermite convention is
\(H_0=1,\ H_1=2x,\ H_{n+2}=2xH_{n+1}-2(n+1)H_n\).

[Exact preregistration #37598](https://github.com/the-omega-institute/trureturing/issues/37598)
· [Source](https://arxiv.org/pdf/1203.4419v1#page=18)
· [Definitions](https://arxiv.org/pdf/1203.4419v1#page=17).

## Motivation

The frozen `D5/S3/Analytic/Polynomial/HermiteSignedMode` module gives the
physicists Hermite polynomials by their finite rational coefficient
formula. Evaluating that formula at one half gives the comparison
sequence for the first column of the beta triangle.

## Gap

The finite labelled ideal count gives values at nonnegative axis counts.
The conjecture concerns the coefficients of its normalized rational
polynomial and a signed transform across different rows. The argument
needs both the identification of that polynomial and a cancellation
bound uniform across the rows of the transform.

## Route

Multisets of labelled axes are order-isomorphic to the actual coordinate
vectors. Removing the origin and unit vectors gives extra ideals.
Fix the downward closure K of the degree-at-least-three nodes. Every
remaining extra is a freely chosen quadratic node. With p nodes, b
quadratic nodes and t active axes in K, the contribution of each
full-support labelled K to A_m(r) is
\(\binom rt\binom{\binom{r+1}2-b}{m-p}\). For r<t the first factor vanishes.

For every active axis i there is a triple i,j,k contained in a higher
node. The three pair-incidence vectors satisfy
\(v_{ij}+v_{ik}-v_{jk}=2e_i\), including repetitions. The span contains
all independent active coordinate vectors, so b≥t. A nonempty skeleton
has an additional higher node and hence p>t.

After normalization, a contribution is

\[
\frac{2^p(m)_{\underline p}}{t!}(r)_{\underline t}
\prod_{i=0}^{m-p-1}(r^2+r-2(b+i)).
\]

Reverse the product at its degree bound. The deficit-d coefficient of
the reversed quadratic product has forward differences zero above order d.
Its top difference satisfies the Hermite recurrence, by the discrete
product rule applied to the affine factor b+q.

Gregory-Newton expansion writes that deficit coefficient in the binomial
basis through degree d. Multiplication by the falling factorial and shift
of the argument raise the order by at most p, including m<p where the
factor vanishes. A nonempty skeleton has additional deficit 2p-t, so its
contribution to the nth column has difference order at most n-p+t<n.
The finite nth inverse binomial transform therefore annihilates all such
contributions. The empty skeleton remains and proves the actual beta
recurrence with its two initial values.

At one half, the powers of two in the frozen Hermite formula cancel.
Separating the constant summand and shifting the remaining summands
gives the same recurrence and initial values.

## Falsifier

A natural index for which the finite transform of the normalized
labelled counts differs from the corresponding frozen Hermite value
would refute the conjecture. The comparison includes index zero and
counts decomposable diagrams and distinct labellings.

## Evidence

Equation (3.1) specifies the coefficients and equation (3.4) specifies
the transform. Proposition 2.6 identifies the labelled count. Table 6
gives the first entries (1,1,-1,-5,1,41), consistent with the physicists'
normalization given by DLMF 18.5.13.

- [Source note](../Library/Combinatorics/govindarajan2012higher.md)
- [Physicists Hermite coefficient formula](https://dlmf.nist.gov/18.5.E13)

## Triage

Theorem. The target is the first beta column for all natural indices.
The argument uses the finite transform (3.4) without assuming
Conjecture 3.2. Conjecture 3.1 concerns alpha integrality and its proof
audit leaves this identity outside its scope. [Related issue #22384](https://github.com/the-omega-institute/trureturing/issues/22384)

## ASSUMED-UNVERIFIED

The full 2013 journal text and exhaustive literature priority remain
unverified. The target here is the pinned arXiv v1 statement.
