---
slug: sikora-2026-alon-tarsi-gap
bibkey: sikora2026alon
doi: null
url: https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.result
---

# The clipped Alon–Tarsi collapse has unbounded error at chromatic number two

## Problem

In *An Alon–Tarsi analogue of Ohba's theorem*, Witold Sikora asks in
Question 9.2 whether
$|f(G)-\max_\pi(\operatorname{AT}(M_\pi)-\chi(G))|$ is bounded by a
function of $\chi(G)$ for nonempty finite simple graphs. Disconnected
graphs are allowed. The threshold $f(G)$ is the least $k\ge 0$ for which
$\operatorname{AT}(G\vee K_k)=\chi(G)+k$. The maximum is over partitions
$\pi$ into exactly $\chi(G)$ nonempty independent sets. For classes
$V_i,V_j$, the collapsed multigraph $M_\pi$ has multiplicity
$\max(1,e(V_i,V_j)-|V_i|-|V_j|+2)$ between them.
[Question 9.2, arXiv:2611.37757v1](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2)

### Statement echo and clause correspondence

The graph polynomial multiplies one factor $x_u-x_v$ for each oriented
edge $uv$, with repeated factors for parallel edges. Reversing an edge
changes the overall sign and preserves coefficient support.
$\operatorname{AT}$ is the least $d$ for which a nonzero coefficient
has all exponents strictly below $d$. Theorem 1.1 guarantees that $f(G)$
exists. [Theorem 1.1](https://arxiv.org/html/2611.37757v1#S1.Thmtheorem1)
[Polynomial conventions](https://arxiv.org/html/2611.37757v1#S2)

At $\chi(G)=2$, surjective proper colourings by two labels represent
exactly the optimal partitions, up to label exchange. The collapse
polynomial is $(x_0-x_1)^t$ for the sole clipped multiplicity $t$.
The Lean proposition `claim` asks for one natural bound $B$ that
works for every finite graph of chromatic number two. It expresses
the two least thresholds through coefficient support and takes the
absolute difference over the integers. Any function of chromatic
number as in Question 9.2 would give such a $B$ at two.

## Motivation

The join threshold measures how large a universal clique must be
before the Alon–Tarsi number reaches the chromatic number. The
collapse estimates this threshold using the edge count between
colour classes and the sizes of those classes. Isolated vertices
increase the class sizes while leaving the complete bipartite
component and its obstruction to small join thresholds intact.

## Gap

For $K_{m,m}$ with $m^2$ isolated vertices, the collapsed multigraph
is a single edge for every optimal colouring. The exact gap is
$\lfloor(m-1)^2/2\rfloor$ by Theorem 1.4. This literature deduction
uses circuit rank $(m-1)^2$ for the complete bipartite component
and zero for the isolates. The Lean refutation uses coefficient
absence at each $k\le B$. [Theorem 1.4](https://arxiv.org/html/2611.37757v1#S1.Thmtheorem4)

## Route

Given $B\in\mathbb N$, set $m=2B+4$ and let
$G=K_{m,m}\sqcup m^2K_1$. The complete bipartite part gives a proper
two-colouring, which extends to the isolates, and any edge forces
both colours. Every proper two-colouring puts all $m^2$ edges
across its two classes, whose sizes add to $2m+m^2$. The unclipped
multiplicity is $m^2-(2m+m^2)+2=2-2m\le 1$. The resulting single-edge
polynomial has a degree-one term with coefficient $1$ and has no
constant term. Thus $\operatorname{AT}(M_\pi)=2$ for every optimal
colouring, and the maximum collapse correction is zero.

For any $0\le k\le B$, the polynomial of $K_{m,m}\vee K_k$ is
homogeneous of degree $m^2+2mk+\binom{k}{2}$ on $2m+k$ variables.
A monomial with each exponent at most $k+1$ has total degree at
most $(2m+k)(k+1)$. The difference satisfies

$$
m^2+2mk+\binom{k}{2}-(2m+k)(k+1)
  =m^2-2m-k(k+1)+\binom{k}{2}
  \ge (2B+4)(2B+2)-B(B+1)
  =3B^2+11B+8>0.
$$

The join polynomial for all of $G$ factors as this core polynomial
with its variables embedded into the full vertex set, times the
edge factors from the isolates to the clique. In the coefficient
sum for any bounded exponent vector, each exponent vector from the
core is coordinatewise at most the full vector, since the two
vectors in each summand add and have nonnegative entries. Every
core coefficient in that sum is therefore zero. This rules out a
nonzero coefficient with all exponents below $2+k$ for the full
join at every $k\le B$.

## Falsifier

The proposed bound would force $f(G)\le B$ because the collapse
correction is zero. At $k=f(G)$ the defining equality for the join
threshold requires a nonzero coefficient with all exponents at
most $k+1$, which the degree argument excludes. The Lean result
has type `¬ claim`.

## Evidence

- The Library note `sikora2026alon` identifies the source question,
  the collapse convention and the exact threshold from Theorem 1.4.
  [Question 9.2](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2)
- The typed Scribe resolution points to
  `D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation.result`.
  [Issue #36407](https://github.com/the-omega-institute/trureturing/issues/36407)
  [Draft PR #36420](https://github.com/the-omega-institute/trureturing/pull/36420)

## Triage

`theorem` with outcome **refuted** for Question 9.2. The formal
counterexample already works with chromatic number two.

### Scope of the settlement

**Literature deductions.** For $r\ge 1$, the disjoint union of $r$
copies of $K_{2,3}$ has no isolates and has $f(G)=r$ by Theorem 1.4.
The $6r$ edges and $5r$ vertices give the same multiplicity $r+2$
for every optimal two-colouring. All terms of $(x-y)^{r+2}$ have nonzero
integer coefficients by the binomial formula. The smallest possible
maximum exponent is $\lceil(r+2)/2\rceil$, attained by splitting the
degree as evenly as possible. Thus the collapse correction is
$\lceil(r+2)/2\rceil-1=\lceil r/2\rceil$, and the gap is
$r-\lceil r/2\rceil=\lfloor r/2\rfloor$. For a connected bipartite
graph with an edge, its circuit rank $t=|E|-|V|+1$ gives
$f(G)=\lfloor t/2\rfloor$ by Theorem 1.4. The clipped multiplicity
is $t+1$, and the same binomial argument gives collapse correction
$\lceil(t+1)/2\rceil-1=\lfloor t/2\rfloor$. A connected graph with
one vertex has both thresholds zero after subtracting the chromatic
number on the collapse side. [Theorem 1.4](https://arxiv.org/html/2611.37757v1#S1.Thmtheorem4)

**Open here.** The corresponding bound for connected graphs of
higher chromatic number remains unresolved here. Question 9.3 has a
separate written proof under independent source review and lies
outside the scope of this Lean result.
[Question 9.3 review, issue #36411](https://github.com/the-omega-institute/trureturing/issues/36411)

## ASSUMED-UNVERIFIED

The novelty claim is limited to the resolution of the question as
posed in arXiv version 1 using the explicit coefficient obstruction
above. The exact bipartite gap calculations follow from the source
theorem and the collapse definition. Priority and the existence of
other settlements beyond the cited source and repository records
remain unverified.
