---
slug: shao-zhao-connected-domination-limit-curve
bibkey: shao2026roots
doi: 10.48550/arXiv.2609.06569
url: https://arxiv.org/abs/2609.06569v5
triage: theorem
motivation_gids:
  - D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination
---

# A noncircular limit arc for connected domination roots

## Problem

Shao and Zhao, arXiv:2609.06569v5, §5.2, Open Problem 4, ask whether genuine
limit curves in the sense of the complete-bipartite analysis of Brown and Tufts
can arise from natural families of connected domination roots. The target
here is this clause. For a finite connected simple graph $G$, write $G[S]$
for the subgraph induced by a vertex subset $S$. The source polynomial is

$$
D_c(G,z)=\sum_{\substack{S\subseteq V(G),\;G[S]\ \mathrm{connected}\\
  \forall v\in V(G)\setminus S\;\exists w\in S:\,v\sim_G w}} z^{|S|}.
$$

Connectedness requires a nonempty induced graph with a path between each
pair of vertices. The sum counts each actual subset once.
[Versioned source](https://arxiv.org/html/2609.06569v5#S5.SS2.SSS0.Px4) ·
[Library note](../Library/GraphInvariants/shao2026roots.md)

For each integer $n\ge1$, let $T_n$ have two terminals $a,b$, $n$ paths
$a,u_i,v_i,b$ with distinct internal vertices, and private pendant leaves
$\ell_a,\ell_b$ adjacent only to $a,b$ respectively. These are all the edges.
There are $2n+4$ vertices, and $T_1$ is the path on six vertices.
A finite root limit is a point $w\in\mathbb C$ for which there are strictly
increasing positive indices $n_j$ and points $z_j\to w$ with
$D_c(T_{n_j},z_j)=0$ for every $j$. The preregistered claim gives the polynomial
for every $n\ge1$, the entire finite root-limit set, and a nontrivial arc with
nonreal points off $|1+z|=1$. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/36573#issuecomment-7287928336)

## Motivation

The frozen module in the front matter supplies the domination predicate
via `SimpleGraph.IsDominating`. Its condition that every vertex belongs
to the set or has a neighbour in it matches the source. The additional
condition here is connectivity of the graph induced by that same set.

## Gap

The shifted circle $|1+z|=1$ already appears in Shao–Zhao Lemma 4.1 and
follows separately from Dod's connected domination formula for $K_{n,n}$
with $n\ge2$. The pendant theta family gives a different locus. The claims
here concern the existence of a genuine limit curve and the exact limit set
for this one family. Root bounds and the coefficient questions have separate
scope. [Dod, Theorem 6.42](https://d-nb.info/1220912212/34) ·
[Coefficient questions](https://github.com/the-omega-institute/trureturing/issues/34367)

## Route

### Counting connected dominating sets

If a terminal is absent from a connected dominating set, its leaf must be
selected for domination and is isolated in the induced graph. Connectivity
then forces the set to be that leaf alone, which fails to dominate the
opposite terminal. Thus both terminals belong to every connected dominating
set. With both selected, all vertices are dominated, and each selected
internal vertex or leaf is adjacent to its terminal. An edge $u_iv_i$
joins the two sides exactly when both internal vertices of path $i$ are
selected. In the absence of such an edge, the selected vertices on the
two sides form a partition with no edge across it and one terminal on
each side. In its presence, both sides are joined and the induced graph
is connected.

With weight $z$ per selected vertex, the forced terminals contribute $z^2$
and the optional leaves contribute $(1+z)^2$. Each internal pair can be
selected in four ways of total weight $1+2z+z^2=(1+z)^2$. The three ways
that omit the crossing edge have total weight $1+2z$. The pairs are
disjoint, so independent choices multiply their weights. Subtracting the
choices with no complete crossing gives the polynomial identity

$$
D_c(T_n,z)=z^2(1+z)^2\big((1+z)^{2n}-(1+2z)^n\big),
\qquad n\ge1.
$$

### The complete finite root-limit set

Put $E=\{z\in\mathbb C: |1+z|^2=|1+2z|\}$. The factor $z^2$ gives the
fixed root $0\in E$, and $(1+z)^2$ gives the fixed root $-1\notin E$.
For $n\ge1$, vanishing of the difference of powers gives equality of the
$n$th powers of the nonnegative moduli $|1+z|^2$ and $|1+2z|$, hence
equality of the moduli. Every root belongs to $\{-1\}\cup E$. This set
is closed by continuity of the moduli, so it contains every finite root
limit. The fixed root $-1$ is attained at all positive indices.

On $\mathbb C\setminus\{-1/2\}$ define
$R(z)=(1+z)^2/(1+2z)$. The pole $-1/2$ lies outside $E$, since the two
moduli there are $1/4$ and $0$. For $w\in E$, $R(w)$ has modulus one.
On any open disk excluding the pole, $R$ is holomorphic and nonconstant.
Constancy with value $c$ would force the monic quadratic
$(1+z)^2-c(1+2z)$ to vanish throughout the disk. The open mapping theorem
therefore makes the image of each such disk centred at $w$ an open
neighbourhood of $R(w)$.

In each image neighbourhood we can find a root of unity of prime order
above any specified bound. Its intersection with the unit circle contains
an arc parametrized by $e^{2\pi i t}$ for $t$ in a nonempty open interval
inside $(0,1)$. For each sufficiently large prime $p$, the interval
contains a fraction $k/p$ with $1\le k<p$, giving order $p$. Starting with
$n_0=0$, for $j\ge1$ choose a disk centred at $w$ of radius at most $1/j$
excluding the pole. In its image choose a root of unity of prime order
$n_j>n_{j-1}$ and take a preimage $z_j$ in the disk. Then $R(z_j)^{n_j}=1$
and multiplication by $(1+2z_j)^{n_j}$ makes the difference of powers
vanish. Thus $D_c(T_{n_j},z_j)=0$ and $z_j\to w$. This argument also
applies at critical points of $R$. Together the two inclusions give
the finite root-limit set $\{-1\}\cup E$.

### A noncircular arc

Write $z=t-1+iy$. The equation for $E$, after squaring nonnegative
quantities, is

$$
(t^2+y^2)^2=(2t-1)^2+4y^2.
$$

For $0\le t\le1/2$, let $s=\sqrt{5-4t}$ and
$y(t)=\sqrt{2-t^2+s}$. Here $s$ and $y(t)$ are strictly positive. The
two sides of the displayed equation become $(2+s)^2$ and $9-4t+4s$
respectively, which agree by $s^2=5-4t$. Thus $\gamma(t)=t-1+iy(t)$
lies in $E$. It is continuous and injective because its real part
recovers $t$. Every point on the arc is nonreal and satisfies
$|1+\gamma(t)|^2=2+s>1$.

If the arc lay in a circle centred at $A-1+iB$ with radius $r$, then
$(t-A)^2+(y(t)-B)^2=r^2$. Hence $2By(t)=s-2At+c$ for a real constant
$c$. Using $t=(5-s^2)/4$ and squaring gives the polynomial identity on
$s\in[\sqrt3,\sqrt5]$

$$
4B^2\left(2-\frac{(5-s^2)^2}{16}+s\right)
 =\left(\frac A2s^2+s+c-\frac{5A}{2}\right)^2 .
$$

Comparing the $s^4$ coefficients gives $-B^2/4=A^2/4$, so $A=B=0$.
Then the left side vanishes identically and the right side has $s^2$
coefficient $1$, a contradiction. The arc lies on no circle.

## Falsifier

A positive index with a different actual-subset coefficient would refute
the polynomial identity. A point of $E$ excluded from the closure of some
tail of the graph root sets, or a convergent increasing-index root sequence
with limit outside $\{-1\}\cup E$, would refute the limit-set equality.
An arc point failing the displayed locus equation, or a circle containing
the arc, would refute the corresponding geometric claim.

## Evidence

- **Mathematical proof.** The route above derives the identity and the
  full finite root-limit set and verifies the arc by explicit algebra.
- **Finite check.** The issue's exact-result comment reports independent
  subset enumeration by domination and induced reachability for
  $1\le n\le6$. Every coefficient agreed, including the check of all
  $65{,}535$ nonempty subsets of the $16$-vertex graph at $n=6$.
  [Exact-result comment](https://github.com/the-omega-institute/trureturing/issues/36573#issuecomment-7287971664)
- **Pinned Lean suppliers.** At the Mathlib revision in the repository
  manifest, `Mathlib.Combinatorics.SimpleGraph.Maps` supplies
  `SimpleGraph.induce`, and
  `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected` supplies
  `SimpleGraph.Connected` and `SimpleGraph.Reachable`.
  `Mathlib.Analysis.Complex.OpenMapping` supplies
  `AnalyticOnNhd.is_constant_or_isOpen` on a preconnected set, and
  `Mathlib.RingTheory.RootsOfUnity.Complex` supplies
  `Complex.isPrimitiveRoot_exp_of_coprime` for a nonzero order and a
  coprime numerator. `Mathlib.Analysis.Real.Sqrt` supplies
  `Real.continuous_sqrt` and `Real.sq_sqrt`, the latter for nonnegative
  radicands.

## Triage

Theorem-level mathematical result for the genuine-curve clause. Lean proof,
kernel and axiom checks, and freeze for this family are pending.

## ASSUMED-UNVERIFIED

Exhaustive literature coverage and priority remain unverified. The cited
sources establish the scope of the prior shifted-circle example and the
separate ordinary-domination comparison.
