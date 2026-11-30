---
slug: teimoori-faal-2026-root-homomorphism-order
bibkey: teimoorifaal2026brestricted
doi: 10.48550/arXiv.2602.24151
url: https://arxiv.org/abs/2602.24151v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.result
---

# Faal's Open Problem 6, first question — homomorphism order and root monotonicity

## Problem

H. Teimoori Faal asks in Section 7, Open Problems, item 6, *Homomorphism Order and Root Monotonicity*, of *A Bivariate B-Restricted Clique Polynomial: From Local Neighborhoods to Global Expansion*, arXiv:2602.24151v1,

> Does $\zeta_G(B)$ induce a partial order on rooted graph pairs $(G,B)$ compatible with graph homomorphisms?

[Exact numbered question](https://arxiv.org/html/2602.24151v1#S7.I2.i6.p1.1) · [DataCite source identity](https://doi.org/10.48550/arXiv.2602.24151)

Section 2.3 defines $\zeta_G(B;y)$ at fixed $y\in[0,1]$ as the maximum negative real zero of $C_B(G;x,y)$ in $x$, with value $-\infty$ if there is no negative real zero. Take root comparison to mean pointwise weak comparison of these values. [Largest Negative Root, Section 2.3](https://arxiv.org/html/2602.24151v1#S2.SS3)

## Motivation

If the root profile induces a partial order, pairs whose profiles agree must represent the same element by antisymmetry. Passing to the quotient by mutual rooted graph homomorphisms still requires this property. On singleton marked sets, a rooted homomorphism sends the marked vertex to the marked vertex.

## Gap

Equality of the root profiles need not identify the rooted homomorphism classes. The question asks for a partial order compatible with graph homomorphisms. The stronger obstruction considered here is failure of antisymmetry for any relation on the rooted homomorphism quotient extending all pointwise weak root comparisons.

## Route

Let $G=C_6$ on vertices $0,\ldots,5$ and let $H$ have the five-cycle $0,1,2,3,4,0$ with leaf $5$ attached to $0$. Both are connected and triangle-free. Mark vertex $1$ in each. Both have six vertices and six edges, with one marked vertex and two edges incident to it. Including the empty clique, their restricted clique polynomials coincide for every $x,y$.

$$C_{\{1\}}(G;x,y)=C_{\{1\}}(H;x,y)=1+(5+y)x+(4+2y)x^2.$$

For every real $y>0$, the discriminant $y^2+2y+9$ is positive and less than $(5+y)^2$. The leading coefficient is positive, so the larger root

$$\frac{-(5+y)+\sqrt{y^2+2y+9}}{2(4+2y)}$$

is real and strictly negative. It is the actual greatest negative real root in both graphs, yielding both weak comparisons at every $y>0$.

At $y=0$, the common polynomial is $(1+x)(1+4x)$, so both graphs have greatest negative real root $-1/4$. This endpoint calculation extends the obstruction to every $y\in[0,1]$ in the source convention. In particular, neither witness uses the $-\infty$ value anywhere on that interval.

The graph $G$ is bipartite, whereas $H$ contains an odd cycle. Composing a homomorphism $H\to G$ with a two-coloring of $G$ would two-color the five-cycle. Thus no such homomorphism exists, even with the marks forgotten. The two rooted homomorphism classes are distinct. Any relation containing the comparisons in both directions violates antisymmetry, whether the underlying pairs are considered up to rooted isomorphism or mutual rooted homomorphism.

## Falsifier

The proposed order fails on these two classes because they admit both weak comparisons and are distinct. A refutation of the witness argument would require a failure of the shared clique polynomial, the actual greatest-negative-root calculation, or the obstruction to a homomorphism from $H$ to $G$.

## Evidence

The frozen theorem `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.result : ¬ claim` rules out an antisymmetric relation on mutual rooted homomorphism classes containing every comparison in `RootCompare`. The Lean comparison requires both actual greatest negative real roots to exist and the first to be at most the second at every real $y>0$. The proof checks the two clique lists, their polynomial identities, the greatest negative roots for $y>0$, and the distinct classes. Its axiom closure is $\{\mathrm{Classical.choice},\mathrm{Quot.sound},\mathrm{propext}\}$. The endpoint $y=0$ follows by the displayed factorization of the same polynomial identity. The source-bound Scribe resolution is Refuted.

## Triage

The first question of item 6 is refuted for pointwise weak root comparison on the source interval. The obstruction also applies at any individually fixed $y\in[0,1]$. The separate second question of item 6 asks, “Can one classify minimal obstructions under this order?” A classification of minimal obstructions and an order on a further quotient identifying equal root profiles remain separate problems.

## ASSUMED-UNVERIFIED

Publication priority and alternative interpretations of homomorphism-compatible orders are outside the verified claim. No separate Lean theorem for the endpoint calculation or for minimality is included.
