---
slug: zhang-dong-2026-chromatic-log-concavity
bibkey: zhangdong2026welsh
doi: 10.48550/arXiv.2611.32465
url: https://arxiv.org/abs/2611.32465v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/AlikhaniGhanbariHenningCliqueGluing
---

# Chromatic log-concavity under gluing cliques and odd cycles

## Problem

Let $P_G$ be the ordinary chromatic polynomial of a finite simple graph $G$. At positive integers $k$, $P_G(k)$ counts proper $k$-colorings. Write $\omega(G)$ for the clique number and

$$
\Delta_G(x)=P_G(x)^2-P_G(x-1)P_G(x+1).
$$

Meiqiao Zhang and Fengming Dong ask for classes beyond chordal graphs with $\Delta_G(x)\ge 0$ for every real $x\ge\omega(G)$. Their Theorem 1 gives the general threshold $x\ge |V(G)|-1$, and §5 gives the clique-number threshold for chordal graphs. [Problem 6, §5, p. 11](https://arxiv.org/pdf/2611.32465v1#page=11)

## Motivation

A clique separator lets one count colorings by conditioning on the coloring of the shared clique. The existing strong-domination work uses the same graph gluing operation for a different invariant and motivates the construction here. [Gluing definition in the frozen result](https://github.com/the-omega-institute/trureturing/blob/006b601c747719a3f9e55f6f88744f7d0f14b4a4/Blueprint/D5/S3/Combinatorics/Graph/Domination/AlikhaniGhanbariHenningCliqueGluing.md)

## Gap

The positive-factor argument applies when all three evaluation points lie above two. At clique number two, the requested domain also includes $2<x<3$, where the factor at $x-1$ can have either sign. The exponent of the zero at one, compared with the exponent of the zero at two, determines whether the positive product on this interval can dominate near two.

## Route

In each attachment below the shared clique is exactly the intersection, the two pieces agree on its edges, and every other vertex of the attached piece is fresh. The union contains only the edges of the two pieces.

**Theorem A.** Start with a vertex. Repeatedly attach either a complete graph $K_m$ along a clique $K_s$, where $1\le s<m$, or an odd cycle of length at least five along a vertex or an edge. Every resulting $G$ with $\omega(G)\ge 3$ satisfies $\Delta_G(x)>0$ for every real $x\ge\omega(G)$.

**Theorem B.** Start with an odd cycle of length at least five and attach further odd cycles of length at least five along vertices or edges. The resulting graph is connected and has $\omega(G)=2$. With $c=|E(G)|-|V(G)|+1$,

$$
\bigl[\Delta_G(x)\ge 0\text{ for every real }x\ge 2\bigr]
\quad\Longleftrightarrow\quad c\text{ is odd}.
$$

For odd $c$, equality holds exactly at $x=2$. For even $c$, there is a $\delta>0$ such that $\Delta_G(x)<0$ for every $2<x<2+\delta$.

### Coloring counts for an attachment

Put $(x)_s=\prod_{j=0}^{s-1}(x-j)$. If $H$ and $B$ are glued along $K_s$, then

$$
(x)_s P_{H\cup B}(x)=P_H(x)P_B(x). \tag{1}
$$

For each integer $k\ge s$, there are $(k)_s$ proper colorings of the shared clique. Permuting color labels carries any of them to any other and gives bijections between their extensions on each side. If the extension counts for one shared coloring are $h$ and $b$, the separate graphs have $(k)_s h$ and $(k)_s b$ colorings, and the union has $(k)_s hb$. This gives (1) at infinitely many $k$, hence as a polynomial identity. We take its quotient only where the denominator is nonzero.

A complete graph has polynomial $(x)_m$, so its multiplier in (1) is $\prod_{j=s}^{m-1}(x-j)$. A cycle has

$$
P_{C_\ell}(x)=(x-1)^\ell+(-1)^\ell(x-1).
$$

For $\ell=3$ the right-hand side is $(x)_3$. For $\ell\ge4$, deleting an edge gives a path with polynomial $x(x-1)^{\ell-1}$. Its proper colorings with equal colors on the original endpoints correspond to colorings of $C_{\ell-1}$, obtained by contracting the deleted edge's endpoints. Subtracting this count gives the cycle formula by induction.

Write the odd length as $a+1$ with $a\ge4$ even, and set $y=x-1$. The multiplier for joining along $K_s$, with $s=1,2$, is

$$
q_{a,s}(x)=\frac{y^{2-s}(y^a-1)}{y+1}. \tag{2}
$$

The two denominators in (1) are $x$ and $x(x-1)$, respectively, and $P_{C_{a+1}}(x)=y(y^a-1)$. The multipliers are positive for $x>2$. They are polynomials because $y+1$ divides $y^a-1$ for even $a$.

Every clique of a glued graph lies in one of the two pieces, since vertices exclusive to opposite sides are nonadjacent. The clique number is therefore the maximum of the two clique numbers. Every attached odd cycle stays induced, since later steps add no edges between old vertices. Connectivity follows from the nonempty intersection at each step.

### The midpoint inequality for an odd-cycle factor

For integers $a\ge1$ and $b\ge0$ define

$$
Q(y)=\frac{y^b(y^a-1)}{y+1}
=y^{a+b-1}\frac{y}{y+1}(1-y^{-a}).
$$

At $y>2$ all three factors are positive at $y-1,y,y+1$. Every power $y^d$ with integer $d\ge0$ satisfies the weak midpoint inequality, since $(y-1)^d(y+1)^d=(y^2-1)^d\le y^{2d}$. For the quotient factor,

$$
\left(\frac y{y+1}\right)^2-\frac{y-1}{y}\frac{y+1}{y+2}
=\frac{2y+1}{y(y+2)(y+1)^2}>0.
$$

For the last factor take $U=(y-1)^{-a}$, $V=y^{-a}$ and $W=(y+1)^{-a}$. The power inequality gives $V^2\le UW$, and the arithmetic–geometric mean inequality gives $2V\le U+W$. Since $U,V,W$ lie in $(0,1)$, applying the same inequality to $1-U$ and $1-W$ gives

$$
(1-U)(1-W)\le\left(\frac{2-U-W}{2}\right)^2\le(1-V)^2.
$$

Multiplying the three inequalities yields $Q(y)^2>Q(y-1)Q(y+1)$. Applying this with $b=2-s$ shows that every $q_{a,s}$ obeys the strict midpoint inequality for $x>3$.

### Proof of Theorem A

For $x>\omega(G)\ge3$, equation (1) factors $P_G$ at each of $x-1,x,x+1$ into the initial linear factor, the linear factors from complete-graph attachments, and the odd-cycle factors in (2). All are positive at these three arguments. Indeed, $x-1>2$ and every complete piece has $m\le\omega(G)$, so $x-1>m-1$. Each linear factor has $(x-1-j)(x+1-j)=(x-j)^2-1<(x-j)^2$, and each cycle factor satisfies the strict midpoint inequality above. The product gives $\Delta_G(x)>0$.

At $x=\omega(G)$, all factors in the product for $P_G(\omega(G))$ are positive. A clique of size $\omega(G)$ rules out any proper coloring with $\omega(G)-1$ colors. Thus $P_G(\omega(G)-1)=0$ and $\Delta_G(\omega(G))=P_G(\omega(G))^2>0$.

### Proof of Theorem B

Let the cycle lengths be $a_i+1$, with $a_i\ge4$ even, and let $e$ count edge attachments. The first cycle has cycle rank one. A vertex attachment adds $a_i+1$ edges and $a_i$ vertices, and an edge attachment adds $a_i$ edges and $a_i-1$ vertices. Each increases the cycle rank by one. Thus the number of pieces is $c$ and $0\le e\le c-1$. The clique maximum rule gives $\omega(G)=2$.

There are $c-1$ divisions by $t$ and a further $e$ divisions by $t-1$ in (1). For every $t>1$,

$$
P_G(t)=t^{1-c}(t-1)^{c-e}\prod_{i=1}^c\bigl((t-1)^{a_i}-1\bigr). \tag{3}
$$

In particular, $P_G(t)>0$ for $t>2$, and $P_G(2)=0$. Also $P_G(1)=0$, as the graph has an edge.

For $x>3$, write the initial cycle polynomial as $xq_{a_1,1}(x)$ and use (2) for the later multipliers. All factors are positive at $x-1,x,x+1$ and obey the strict midpoint inequality. At $x=3$, the inequality is strict because $P_G(2)=0<P_G(3)$.

If $2<x<3$, each factor $(x-2)^{a_i}-1$ in (3) at $t=x-1$ is negative. The prefactor is positive, so $P_G(x-1)$ has sign $(-1)^c$. For odd $c$, this gives $P_G(x)^2>0>P_G(x-1)P_G(x+1)$. At $x=2$ both sides are zero because $P_G(2)=P_G(1)=0$.

For even $c$, let $\varepsilon$ tend to $0$ through positive values. Equation (3) implies

$$
\frac{P_G(1+\varepsilon)}{\varepsilon^{c-e}}\longrightarrow (-1)^c=1,
\qquad
\frac{P_G(2+\varepsilon)}{\varepsilon^c}\longrightarrow
2^{1-c}\prod_{i=1}^c a_i>0.
$$

The first limit uses $\varepsilon^{a_i}-1\to-1$. The second uses $\bigl((1+\varepsilon)^{a_i}-1\bigr)/\varepsilon\to a_i$. Since $P_G(3+\varepsilon)\to P_G(3)>0$ and $2c-(c-e)=c+e>0$,

$$
\frac{\Delta_G(2+\varepsilon)}{\varepsilon^{c-e}}
\longrightarrow -P_G(3)<0.
$$

The denominator is positive, so $\Delta_G(2+\varepsilon)<0$ for all sufficiently small positive $\varepsilon$. This proves necessity and the stated interval of failure.

## Falsifier

### Nonchordal families

Attach $r\ge1$ pentagons to a triangle along the same edge. The graph has $3+3r$ vertices and clique number three. Every pentagon remains induced. The graph is 2-connected, since deleting any vertex from a union of two 2-connected pieces glued along an edge leaves both sides connected and at least one common vertex. Theorem A applies for every $x\ge3$.

A single pentagon and three pentagons glued along one common edge illustrate Theorem B with $c=1$ and $c=3$. Both have clique number two and satisfy the inequality for every real $x\ge2$, with equality only at two. More generally, any odd number of pentagons sharing just one common edge gives such a 2-connected graph. The cycle rank counts the pieces even when their union has additional simple cycles.

### An exact obstruction to closure under edge gluing

Take the edge $uv$ and the paths $u-a-b-c-v$ and $u-d-e-f-v$, with all six internal vertices distinct. This is the theta graph $\Theta(1,4,4)$, consisting of two pentagons sharing the edge $uv$. It is 2-connected with eight vertices, nine edges, clique number two, and cycle rank two. Equation (1) gives

$$
P_G(x)=\frac{((x-1)^5-(x-1))^2}{x(x-1)}
=x(x-1)(x-2)^2(x^2-2x+2)^2.
$$

The final expression is the polynomial at every $x$. Substitution gives

$$
P_G(3/2)=75/256,\qquad P_G(5/2)=2535/256,\qquad P_G(7/2)=264915/256
$$

and

$$
\Delta_G(5/2)=\frac{2535^2-75\cdot264915}{256^2}=-420075/2048.
$$

Each separate pentagon satisfies the requested inequality. Their union shows that the property at the real clique-number threshold can fail under an edge gluing.

Sokal’s earlier generalized-theta formula specializes to the displayed polynomial for `Θ(1,4,4)`. The midpoint deficit follows by the substitutions above. [Sokal, Proposition 2.3, equation (2.34)](https://arxiv.org/pdf/cond-mat/0012369v3#page=16)

## Evidence

Meiqiao Zhang and Fengming Dong posed Problem 6. GPT Pro proposed the class results, and Codex checked the argument and prepared the trureturing exposition. The clique-gluing product and cycle polynomial are standard. The contribution is the real-threshold proof for the specified constructions, the exact cycle-rank criterion within the odd-cycle class, and the rational obstruction. [Public proof](https://github.com/the-omega-institute/trureturing/issues/37279#issuecomment-7304360287) [Primary source and prior work](../Library/TriangleFreeGraphs/zhangdong2026welsh.md)

Lean proves strict positivity for every real center at least the clique number in `CycleCliqueAssembly` when the clique number is at least three. This covers Theorem A and allows even cycle attachments. For `EdgeCycleAssembly`, Lean classifies the edge-only subfamily of Theorem B by the parity of the count of odd attachment pieces. The written proof above also treats vertex attachments at clique number two and identifies the piece count with the cycle rank in Theorem B. The algebraic check covers the midpoint inequality for $Q$ over a linearly ordered field and the three rational polynomial values and deficit for the theta example. [Graph classification in Lean](../D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.lean) · [Written proof](https://github.com/the-omega-institute/trureturing/issues/37279#issuecomment-7304360717)

## Triage

The two theorems give classes answering Problem 6. The equivalence classifies the graphs in Theorem B, and the eight-vertex example gives an obstruction to unrestricted edge gluing at the clique threshold.

## ASSUMED-UNVERIFIED

Historical priority remains unverified. The inspected literature establishes the earlier integer, order-dependent and maximum-degree results and related work on polygon-tree chromatic polynomials. No earlier statement of either complete theorem was identified in the sources whose mathematical content could be checked. The full texts of Brenti, Dong–Koh–Teo and the polygon-tree references remain outside that determination. [Literature scope](../Library/TriangleFreeGraphs/zhangdong2026welsh.md#prior-work-and-scope)
