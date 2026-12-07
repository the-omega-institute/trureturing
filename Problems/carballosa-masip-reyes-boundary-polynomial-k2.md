---
slug: carballosa-masip-reyes-boundary-polynomial-k2
bibkey: carballosamasipreyes2027boundary
doi: 10.1016/j.disc.2026.115380
url: https://arxiv.org/abs/2505.04092v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.cyclic_cubic_factor_of_connected_nine_vertex_graph
---

# The boundary-polynomial factor that detects a two-vertex component

## Problem

Let $G=(V,E)$ be a finite simple undirected graph. For $S\subseteq V$, define
its outer vertex boundary and the boundary polynomial by

$$
\partial_G S=\{v\in V\setminus S : v\text{ has a neighbor in }S\},
\qquad
B_G(x,y)=\sum_{S\subseteq V} x^{|\partial_G S|}y^{|S|}.
$$

Problem 4.3 in the indexed journal article by Carballosa,
Masip, and Reyes asks whether there exists a finite connected graph $H$
other than the single vertex $K_1$ such that, for every finite simple graph
$G$, $B_H$ divides $B_G$ exactly when $G$ has a component isomorphic to $H$.
This paraphrases the question and its immediately preceding paragraph. See the source note for
the evidence on its wording and coefficient ring.
[Source and access record](../Library/Algebra/carballosamasipreyes2027boundary.md)
· [Problem #37688](https://github.com/the-omega-institute/trureturing/issues/37688)

**Theorem.** Let $m_2(G)$ count the components of $G$ isomorphic to the
two-vertex complete graph $K_2$, and put $f=1+2xy+y^2$. For every integer
$r\ge 0$,

$$
f^r\mid B_G(x,y)\quad\Longleftrightarrow\quad r\le m_2(G).
$$

This holds in $\mathbb Z[x,y]$ and after coefficient extension to any
commutative ring with identity of characteristic zero, in particular
every characteristic-zero field. The case $r=1$, together with
$B_{K_2}=f$, gives $H=K_2$ as a witness to the existential question.
The graph on no vertices is included.

## Motivation

An empty-boundary set is a union of connected components. Thus $B_{0,1}=
[x^0y]B_G$ counts isolated vertices, and $B_{0,2}=[x^0y^2]B_G$ counts
two-vertex components together with pairs of isolated vertices. This
gives $m_2(G)=B_{0,2}-\binom{B_{0,1}}{2}$, the recovery formula in
Theorem 2.2(vii) of the preprint. Divisibility asks whether the
polynomial of the two-vertex component itself detects that component.
[Preprint, §2](https://arxiv.org/pdf/2505.04092v1)

## Gap

The product formula for disjoint unions gives divisibility as soon as
a $K_2$ component is present. The converse requires excluding an
accidental factor of the same form from every other connected graph.
For connected $G$, setting $x=0$ gives $B_G(0,y)=1+y^{|V|}$. Even
$1+y^6$ is divisible by $1+y^2$, so this specialization leaves all
orders congruent to $2$ modulo $4$ as candidates.

## Route

### Coefficient extension and primeness

For $r>0$, $f^r$ is monic of degree $2r$ in $y$. Division in
$\mathbb Z[x][y]$ yields a quotient and a remainder of $y$-degree
less than $2r$. A characteristic-zero commutative ring $R$ has an
injective integer coefficient map. The image of the integral division is
the unique division by the same monic polynomial in $R[x][y]$. Its
remainder vanishes exactly when the integral remainder does. Thus it
suffices to prove the theorem over the integers. The case $r=0$ holds
immediately.

Over $\mathbb Q$, the relation $f=0$ gives $y(y+2x)=-1$. In the quotient
$y$ is a unit, with inverse $-(y+2x)$, and $x=-(y+y^{-1})/2$. Hence

$$
\mathbb Q[x,y]/(f)\ \cong\ \mathbb Q[t,t^{-1}],
\qquad
\bar y\longmapsto t,\quad \bar x\longmapsto -(t+t^{-1})/2 .
$$

The displayed substitution kills $f$. Its inverse sends $t$ to $\bar y$
and $t^{-1}$ to $-(\bar y+2\bar x)$, so the quotient is a domain.
The integral quotient $\mathbb Z[x,y]/(f)$ injects into it since
each class has a unique monic remainder of the form $a(x)+yb(x)$.
Therefore $f$ is prime in $\mathbb Z[x,y]$. The same Laurent ring
argument works over every characteristic-zero field.

### The restrictions on a connected graph

Assume $G$ is connected and nonempty, write $n=|V|$, and suppose
$B_G=fQ$. The quotient $Q$ has integer coefficients by the monic
division argument. The only subsets with empty boundary are
$\varnothing$ and $V$, because every nonempty proper subset has an edge
to its complement. It follows that $1+y^2$ divides $1+y^n$ in
$\mathbb Z[y]$. Modulo $1+y^2$ the residues for $n\equiv0,1,2,3\pmod 4$
are $2,1+y,0,1-y$, respectively. Hence $n=4s+2$ for some $s\ge 0$.

Evaluation and differentiation in $y$ give

$$
\begin{aligned}
B_G(x,1)&=2(x+1)Q(x,1),\\
\partial_y B_G(x,1)&=2(x+1)\bigl(Q(x,1)+\partial_y Q(x,1)\bigr).
\end{aligned}
$$

In particular, the integers

$$
a=[x]\partial_y B_G(x,1)
  =\sum_{|\partial_G S|=1}|S|,
\qquad
b=[x^2]B_G(x,1)
  =\#\{S\subseteq V:|\partial_G S|=2\}
$$

are both even. In the first sum $S$ ranges over subsets of $V$.

### The parity obstruction

Suppose $n>2$. For $T\subseteq V$, let $\mathcal F(T)$ be the family of
subsets $S\subseteq V\setminus T$ such that $\partial_G S\subseteq T$.
This condition says there is no edge of the induced graph $G-T$ between
$S$ and its complement in $V\setminus T$. Complementing in
$V\setminus T$ preserves the condition and has no fixed points whenever
$V\setminus T$ is nonempty. Thus $\lvert\mathcal F(T)\rvert$ is even
for $|T|=1$ or $2$.

Write $c_1$ for the number of subsets of $V$ whose boundary has size
one. In $\mathcal F(\{v\})$, the empty set has empty boundary and
every other member has boundary $\{v\}$, by connectedness. Consequently

$$
c_1=\sum_{v\in V}\bigl(\lvert\mathcal F(\{v\})\rvert-1\bigr)
\equiv n\pmod 2.
$$

Now count pairs $(T,S)$ with $|T|=2$ and $S\in\mathcal F(T)$ by
fixing $S$. The empty set contributes $\binom n2$ pairs and the full
set contributes none. A set with singleton boundary contributes
$n-1-|S|$ pairs, because the second member of $T$ must be outside
$S\cup\partial_G S$. A set with boundary of size two determines $T$.
Larger boundaries contribute no pairs. Therefore

$$
\sum_{|T|=2}\lvert\mathcal F(T)\rvert
=\binom n2+(n-1)c_1-a+b.
$$

The left side is even and $(n-1)c_1\equiv(n-1)n\equiv0\pmod2$, so
$a+b\equiv\binom n2\pmod2$. But $\binom n2=(2s+1)(4s+1)$ is odd for
$n=4s+2$, contradicting the two even coefficients.

The same count gives the exact deletion identity. Let $c(G-T)$ be
the number of components of $G-T$. The members of $\mathcal F(T)$
are precisely unions of these components, so
$\lvert\mathcal F(T)\rvert=2^{c(G-T)}$, with $c(\varnothing)=0$.
For $T=\{v\}$ each remaining vertex occurs in half of the unions,
since membership of its component determines whether it is included.
The empty set contributes zero to the sum of their sizes. It follows
that $2a=(n-1)\sum_v\lvert\mathcal F(\{v\})\rvert=(n-1)(c_1+n)$.
Substituting into the double count gives

$$
a+b=\binom n2+\sum_{|T|=2}2^{c(G-T)} .
$$

For $n=2$ the sole pair deletion leaves the graph on no vertices, so
its term is $2^0=1$. The parity contradiction requires $n>2$.
On one vertex the polynomial is $1+y$. On two vertices a connected
simple graph is $K_2$, and its four subsets contribute
$1,xy,xy,y^2$. Hence $K_2$ is the only connected graph whose
boundary polynomial is divisible by $f$.

### Exact multiplicity for all graphs

If $G_i$ are the connected components of $G$, each subset of $V$
corresponds to an independent choice of a subset in every $G_i$.
Both its size and its outer boundary size add over the components.
It follows that $B_G=\prod_i B_{G_i}$, also for the graph on no
vertices, where the product and the boundary polynomial both equal $1$.

This gives $B_G=f^{m_2(G)}U$, where $U$ is the product over the
remaining components. Primeness gives $f\nmid U$ since it divides
none of the factors and cannot divide the empty product $1$.
Cancelling $f^{m_2(G)}$ in $\mathbb Z[x,y]$ shows
$f^{m_2(G)+1}\nmid B_G$. This proves the stated equivalence.

## Falsifier

A connected graph other than $K_2$ with zero remainder on monic
division of $B_G$ by $f$ in $\mathbb Z[x][y]$ would falsify the
connected-graph step. In characteristic two, the statement itself
fails. Two isolated vertices have $B_G=(1+y)^2=1+y^2=f$ over
$\mathbb F_2$ and have no $K_2$ component.

## Evidence

The proof uses the integer quotient to connect polynomial divisibility
to parity, then counts actual vertex subsets using complement in
induced deletions. For a related use of factorization of a finite graph
polynomial, see the repository's cubic factor result for the ordinary
domination polynomial. [Cubic factor result](../D5/S3/Combinatorics/Graph/Domination/CyclicCubicFactor.lean)

## Triage

Theorem-level written proof of the $K_2$ criterion and exact
multiplicity for every finite simple graph in characteristic zero.
Positive odd characteristic is outside the theorem's scope.

## ASSUMED-UNVERIFIED

The indexed publisher text confirms §4, the number of the problem and its
existential component question. The available text loses some mathematical
symbols and gives no coefficient ring for Problem 4.3. The typeset journal
formulas could not be checked against the publisher PDF. The opened arXiv
v1 ends with §3 and its references. Priority of the
divisibility converse beyond the inspected literature remains
unverified. [Source and access record](../Library/Algebra/carballosamasipreyes2027boundary.md)
