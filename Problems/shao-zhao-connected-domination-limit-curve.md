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
can arise from natural families of connected domination roots. The pendant
theta family below gives such a curve. For a finite connected simple graph
$G$, write $G[S]$ for the subgraph induced by a vertex subset $S$. The source
polynomial is

$$
D_c(G,z)=\sum_{\substack{S\subseteq V(G),\;G[S]\ \mathrm{connected}\\
  \forall v\in V(G)\setminus S\;\exists w\in S:\,v\sim_G w}} z^{|S|}.
$$

Connectedness requires a nonempty induced graph with a path between each
pair of vertices. The sum counts each actual subset once.
[Versioned source](https://arxiv.org/html/2609.06569v5#S5.SS2.SSS0.Px4) ·
[Library note](../Library/Zeros/shao2026roots.md)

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

The module in the front matter provides the related predicate `SimpleGraph.IsDominating`.
`ConnectedSelections` defines `IsDominatingSet` directly for the pendant
theta graph. Every vertex belongs to the set or has a neighbour in it.
The induced graph on the same set must also be connected.

## Gap

Brown and Tufts study limit curves for ordinary domination roots of complete
bipartite graphs. For connected domination, Shao and Zhao's Lemma 4.1 gives
density on the shifted circle $|1+z|=1$ via clique substitution. The same
circle is the limit set of the connected domination roots of $K_{n,n}$
as $n\to\infty$, using Dod's formula for $n\ge2$.
[Brown–Tufts](https://doi.org/10.1007/s00373-013-1306-z) ·
[Shao–Zhao, Lemma 4.1](https://arxiv.org/html/2609.06569v5#S4.Thmtheorem1) ·
[Dod, Theorem 6.42](https://d-nb.info/1220912212/34)

Dod's Lemma 6.57 converts the vertex-subset polynomial to connected domination
reliability by the change $z=p/(1-p)$ with $p\ne1$. With the $2n+4$ vertices
of $T_n$ and the subset evaluation below, this gives

$$
D\mathrm{Rel}_c(T_n,p)
  =(1-p)^{2n+4}D_c\!\left(T_n,\frac{p}{1-p}\right)
  =p^2\big[1-(1-p^2)^n\big].
$$

The simplification uses $1+z=1/(1-p)$ and $(1-p)^2(1+2z)=1-p^2$.
At $p=1$ the defining reliability polynomial has value $1$, since the
full vertex set is connected and dominating. The final expression has the
same value there. [Dod, Definition 6.56 and Lemma 6.57](https://d-nb.info/1220912212/34)

Brown and DeGagné's equation (1) gives $1-(1-p^2)^n$ as the two-terminal
edge reliability of $n$ internally disjoint length-two paths, with
independent edge operation. Their proof of Theorem 3.1 gives the
root-of-unity equation, which at fixed path length two is
$1-p^2=\omega$ with $\omega^n=1$. The $n$th roots of unity approximate
every point on the unit circle as $n\to\infty$, and square roots of
$1-\omega$ can be chosen to converge to each lift. This gives the
fixed-length limit curve $|1-p^2|=1$. For $z\ne-1$, the inverse substitution
$p=z/(1+z)$ gives $1-p^2=(1+2z)/(1+z)^2$. Since $p=1$ lies off the
reliability curve, the substitution identifies the entire curve with
$|1+z|^2=|1+2z|$. The factor $(1+z)^2$ in the connected domination
polynomial contributes the separate root $z=-1$, which lies off the curve.
[Brown–DeGagné, equation (1) and proof of Theorem 3.1](https://arxiv.org/abs/2006.09908v1)

The actual connected dominating vertex subsets of the pendant length-three
theta graphs realize this curve and answer the limit-curve clause. The
root-bound and coefficient questions have separate scope.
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

For the reverse inclusion, Lean constructs an approximating root at every
positive index. Use the fixed root at $z=0$. For any other $z\in E$, put
$w=(1+z)^2/(1+2z)$. The pole $-1/2$ lies outside $E$ since the two sides
of its defining equation there are $1/4$ and $0$. Thus $|w|=1$.
If $w=1$, the equation $(1+z)^2=1+2z$ forces $z=0$.
Set $c=z+1-w$. Expanding $(1+z)^2=w(1+2z)$ gives
$c^2=w(w-1)\ne0$.

Use the principal argument to set $\alpha=(\arg w+2\pi)/(2\pi)>0$,
so $\exp(2\pi i\alpha)=w$. For each $n\ge1$, take
$u_n=\exp(2\pi i\lfloor n\alpha\rfloor/n)$. Then $u_n^n=1$ and $u_n\to w$,
since $0\le\alpha-\lfloor n\alpha\rfloor/n<1/n$. Define

$$
s_n=\left(\frac{u_n(u_n-1)}{c^2}\right)^{1/2},
\qquad z_n=u_n-1+c\,s_n,
$$

using the principal complex square root. The quotient tends to $1$, where
the square root is continuous and equals $1$. Hence $z_n\to w-1+c=z$.
Because $c^2s_n^2=u_n(u_n-1)$, expanding $(z_n+1-u_n)^2$ gives
$(1+z_n)^2=u_n(1+2z_n)$. Raising this equality to the $n$th power makes
the difference of powers vanish, so $D_c(T_n,z_n)=0$. Together the
two inclusions give the finite root-limit set $\{-1\}\cup E$.

### An explicit arc outside the shifted unit circle

Write $z=t-1+iy$. The equation for $E$, after squaring nonnegative
quantities, is

$$
(t^2+y^2)^2=(2t-1)^2+4y^2.
$$

For $0\le t\le1/2$, let $s=\sqrt{5-4t}$ and
$y(t)=\sqrt{2-t^2+s}$. Here $s$ and $y(t)$ are strictly positive. The
two sides of the displayed equation become $(2+s)^2$ and $9-4t+4s$
respectively, which agree by $s^2=5-4t$. Thus $\gamma(t)=t-1+iy(t)$
lies in $E$. The square roots are continuous and the real part recovers
$t$, so $\gamma$ is continuous and injective. Every point on the arc
has positive imaginary part and satisfies $|1+\gamma(t)|^2=2+s>1$.

### Prose proof that the arc lies on no circle

If the arc lay in a circle centred at $A-1+iB$ with radius $r$, then
$(t-A)^2+(y(t)-B)^2=r^2$. Hence $2By(t)=s-2At+c$ for a real constant
$c$. Using $t=(5-s^2)/4$ and squaring gives the polynomial identity on
$s\in[\sqrt3,\sqrt5]$

$$
4B^2\left(2-\frac{(5-s^2)^2}{16}+s\right)
 =\left(\frac A2s^2+s+c-\frac{5A}{2}\right)^2 .
$$

Equality on an interval forces equality of coefficients. Comparing the $s^4$
coefficients gives $-B^2/4=A^2/4$, so $A=B=0$.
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

- **Compiled Lean statements.** The five pendant theta modules classify
  connected dominating subsets, sum their weights, characterize the finite
  root-limit set, verify the arc parametrization, and assemble the results
  in `ConnectedDominationRoots.result`. Its formula is an equality of complex
  evaluations for every $n\ge1$ and $z\in\mathbb C$. The theorem proves
  that $\gamma$ is continuous and injective on $[0,1/2]$, that the interval
  has an interior point, and that every image point is a root limit with
  positive imaginary part and $|1+z|>1$. The exclusion of every circle is
  proved in prose above.
  [ConnectedSelections](../D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections.lean) ·
  [SelectionWeights](../D5/S3/Combinatorics/Graph/PendantTheta/SelectionWeights.lean) ·
  [RootLimits](../D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.lean) ·
  [EquimodularArc](../D5/S3/Combinatorics/Graph/PendantTheta/EquimodularArc.lean) ·
  [ConnectedDominationRoots](../D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.lean)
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
  `Mathlib.Analysis.SpecificLimits.Basic` supplies
  `tendsto_nat_floor_mul_div_atTop` for the angle approximation.
  `Mathlib.Analysis.SpecialFunctions.Pow.Continuity` supplies
  `continuousAt_cpow_const` for continuity of the complex square root at $1$,
  and `Mathlib.Analysis.SpecialFunctions.Pow.Complex` supplies
  `Complex.cpow_ofNat_inv_pow` for squaring it. `Mathlib.Analysis.Real.Sqrt`
  supplies `Real.continuous_sqrt` and `Real.sq_sqrt` for the real
  square roots in the arc parametrization.

## Triage

Theorem-level result for the limit-curve clause.

## ASSUMED-UNVERIFIED

Exhaustive literature coverage and priority for the connected-domination
realization remain unverified.
