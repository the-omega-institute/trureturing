---
slug: lin-2026-interval-edge-coloring-clique-free-six-all-orders
bibkey: lin2026takagi
doi: 10.48550/arXiv.2612.05310
url: https://arxiv.org/abs/2612.05310v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.exists_actual_even_cut_profile
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.potential_endpoints
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/CliqueFreeSixOrderThree.isGreatest_cliqueFree_seven_of_three_mul
---

# Lin’s clique-restricted maximum span at every order

## Problem

For $r=6$, determine $M_6(n)$ at orders $n\ge2$ in the two residue classes $n\equiv1,2\pmod3$, including $n=2$ and $n=4$. The maximum ranges over interval edge colorings of finite simple graphs on exactly $n$ vertices with at least one edge and no clique on seven vertices. The colors are $1$ through $w$, all occur, and the incident colors at each nonisolated vertex are distinct and consecutive. Isolates count toward the order, and disconnected graphs are allowed. [Lin v1, §11, printed p. 31](https://arxiv.org/html/2612.05310v1#S11) · [Library note](../Library/EdgeLabeling/lin2026takagi.md) · [Preregistration #43638](https://github.com/the-omega-institute/trureturing/issues/43638)

## Motivation

Lin’s Theorem 10.2 gives $M_6(n)\le\lfloor F_6(n)\rfloor$ for every $n\ge2$. Equation (25) gives $h(n/6)=\mathbf 1_{3\nmid n}/9$, since the fractional parts of $2^{m+1}n/6$ are all zero when $3\mid n$ and alternate between $1/3$ and $2/3$ otherwise. With $\mathcal T(1/6)=1/2$, the specialization is
$$
F_6(n)=\frac{5n}{3}-3+\frac{4\mathbf 1_{3\nmid n}}{3n}.
$$
Its floor is $1$ at $n=2$, $4$ at $n=4$, and $\lfloor(5n-9)/3\rfloor$ at every other order $n\ge2$. Theorem 10.2 also gives equality at the even multiples of three. The order-three theorem supplies $M_6(3g)=5g-3$ for every $g\ge1$. [Lin v1, Equation (25)](https://arxiv.org/html/2612.05310v1#S10.E25) · [Lin v1, Theorem 10.2](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem2) · [Order-three dossier](lin-2026-interval-edge-coloring-clique-free-six-order-three.md)

## Gap

The remaining classes require $K_7$-free witnesses attaining Lin’s bound at $3g+1$ for $g\ge2$ and at $3g+2$ for $g\ge1$, as well as witnesses at orders $2$ and $4$.

## Route

### Upper bound

Put $\rho(z)=\mathbf 1_{3\nmid z}$. At a cut $x$ with $2b$ active vertices, each color is a matching, and its triangular weight $\max(b-|x-c_t|,0)$ counts a lower bound on its edges internal to the active set, where $c_t$ is its cut coordinate. Summing these weights gives $T$. Turán’s bound on the induced graph gives $3T\le5b^2$. Since $5b^2$ has remainder two modulo three when $3\nmid b$, this sharpens to $3T+2\rho(b)\le5b^2$. At a positive-width cut, the potential $Q$ normalized by $6n$ satisfies $\Delta_b Q(x)=6n(2b^2-T)$, where $\Delta_b f(x)=2f(x)-f(x-b)-f(x+b)$. At empty cuts a unit step has zero triangular weight. [Lin v1, §§2–3 and §10](https://arxiv.org/pdf/2612.05310v1)

Compare $Q$ with $V(x)=nx(n-x)+4n\rho(x)-4x\rho(n)$. The affine correction ensures $V(0)=V(n)=0$ and contributes zero to the second difference. The inequality $\Delta_b\rho(x)\le\rho(b)$ follows because a step divisible by three preserves all three residues, and otherwise the two neighbors cannot both be multiples of three. Thus at every interior cut there is an admissible step with $\Delta_b(Q-V)(x)\ge0$. Both potentials vanish at the boundaries. A negative minimum of $Q-V$ would have a smallest minimizer in the interior, whose left neighbor at the admissible step would have a strictly larger value. This contradicts the second-difference inequality.

For the second endpoint, compare the same $V$ with the reflected potential $x\mapsto Q(n-x)$. Take the step supplied at the original cut $n-x$. Reflection preserves admissibility and swaps the neighbors at distance $b$, so the centered second difference obeys the same bound. Applying the minimum principle at $1$ to each potential gives $2V(1)\le Q(1)+Q(n-1)$. The endpoint identity gives
$$
2\bigl(n(n+3)-4\rho(n)\bigr)\le 6n(2n-2-w),
\qquad
3nw\le n(5n-9)+4\rho(n).
$$
At $n=2$ and $n=4$ this gives $w\le1$ and $w\le4$, respectively. At $n=3$ the correction vanishes. At $n\ge5$, the integer $3w+9-5n$ cannot be positive because multiplying it by $n$ would exceed $4\rho(n)$. Hence the bound in the other orders is $\lfloor(5n-9)/3\rfloor$.

### Attainment

| Order | Span | Witness |
| --- | --- | --- |
| $2$ | $1$ | A single edge of color one |
| $4$ | $4$ | A four-clique attached along that single edge |
| $3g$, $g\ge1$ | $5g-3$ | The order-three witness |
| $3g+1$, $g\ge2$ | $5g-2$ | The order-three witness with a pendant edge in the next color |
| $3g+2$, $g\ge1$ | $5g$ | The order-three witness with a four-clique attached along a color-one edge |

Lin uses the pendant extension in the proof of Corollary 10.6. Choose a vertex incident with the last color. The next color extends its interval by one and gives the fresh vertex a singleton palette. A clique containing that leaf has at most two vertices. [Lin v1, Corollary 10.6](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem6)

The four-clique attachment shifts the old colors by three and fills the new lower colors along the chosen edge. It preserves interval palettes, adds two vertices and three colors, and confines any clique meeting a fresh vertex to the four vertices of the attachment. In both constructions the old vertices induce the old graph.

## Falsifier

A valid $K_7$-free interval coloring at any order $n\ge2$ with span above the stated maximum would contradict the bound. An absent color, a repeated incident color, a gap in a palette, or a seven-clique would invalidate an attaining witness.

## Evidence

The all-order Lean statement is

```lean
theorem IntervalColoring.isGreatest_cliqueFree_seven_all_orders {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {w | ∃ G : Coloring n w, G.toSimpleGraph.CliqueFree 7}
      (if n = 2 then 1 else if n = 4 then 4 else (5 * n - 9) / 3)
```

Here `Coloring` means `IntervalColoring.Coloring` on `Fin n`. The arithmetic is in the naturals. `IsGreatest` gives both an attaining coloring and an upper bound for every attainable span. The carrier includes the edge-empty span-zero coloring. The verified witnesses all have positive span, so the maximum also holds over graphs with at least one edge.

## Triage

The new attaining families and the small-order witnesses complete the $r=6$ question in §11 when combined with the order-three theorem and Lin’s upper bound. [Lin v1, §11](https://arxiv.org/html/2612.05310v1#S11) · [Lin v1, Theorem 10.2](https://arxiv.org/html/2612.05310v1#S10.Thmtheorem2)

## ASSUMED-UNVERIFIED

Broader literature completeness and historical priority for the two residue families $n\equiv1,2\pmod3$ remain unverified after review of the pinned Lin v1 and a bounded literature search.
