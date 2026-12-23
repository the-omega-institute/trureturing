---
slug: lin-2026-interval-edge-coloring-order-21
bibkey: lin2026takagi
doi: 10.48550/arXiv.2612.05310
url: https://arxiv.org/abs/2612.05310v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.exactOptimum21
---

# Lin’s equality question at order 21

## Problem

Yu-Chia Lin asks in §11 of *The Takagi Function and the Maximum Span of Interval Edge-Colorings*, arXiv:2612.05310v1, printed p. 31.

> Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15),
> and determining the remaining non-divisible cases of Mᵣ(n), are natural
> directions for further work.

This dossier concerns the order-21 instance of the first clause. The vertex set has exactly 21 elements, including disconnected graphs and isolates. Theorem 1.2 gives $34\le M(21)\le35$, since $21T(1/21)=296/63$. [Published question](https://arxiv.org/html/2612.05310v1#S11) · [Preregistration #41127](https://github.com/the-omega-institute/trureturing/issues/41127)

## Motivation

The first unresolved odd-order cases of the published equality question require distinguishing the integer capacity upper bound from actual simple graph colorings. At order 21, the difference between 34 and 35 is decisive.

## Gap

Theorem 1.2 leaves the two possibilities 34 and 35 at order 21. The published §11 question requests the classification of equality cases. The order-15 and order-19 results settle separate orders. The preregistered order-21 unit asks whether a 35-coloring exists. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/41127)

## Route

The refined even event cuts retain widths $0\le b_x\le\min(x,21-x)$. For $1\le x\le y<21$ with $y-x<b_x+b_y$, a vertex entered by cut $x$ and still present at cut $y$ is active in every color with coordinate in $[x,y]$. Simplicity injects those colors into distinct neighbors. Lin’s Theorem 11.1 bounds their number by $\min(\Delta(G),y-x+b_x+b_y-1)$, where $\Delta(G)$ is the maximum degree. Lean uses the order-only consequence $\min(20,y-x+b_x+b_y-1)$, since $\Delta(G)\le20$.

Integer comparison bounds the endpoint value $H=C(21)$ between 50 and 55. The potential $Z_x=2x-C(x)$ satisfies the scalar bounds, adjacent width inequalities and triangular second differences. The order-only window cap gives the profile inequality $Z_x-Z_{x-1}+Z_y-Z_{y+1}\ge 2(y-x+1)-\min(20,y-x+b_x+b_y-1)$ for each such window.

Fourteen boxes suffice to exclude all profiles. In each box the unit and triangular passes visit the cuts in the same direction within a sweep. The direction alternates between sweeps. The four windows are $[3,13],[4,14],[7,17],[8,18]$. Each equality between consecutive literal boxes is checked by kernel reduction, and a contradictory lower and upper bound is reached within four sweeps. The branch intervals cover all allowed widths, including zero.

The general four-clique attachment construction shifts the colors of any interval coloring by three and adjoins five edges along a distinguished color-1 edge. The frozen order-19 witness supplies such an edge through its palette coverage property and the construction yields a span-34 coloring. Initial palette truncation excludes every larger span.

## Falsifier

A legal interval edge-coloring on 21 vertices with span at least 35 would contradict the proposed upper bound. A failure of the general attachment proof to preserve the required coloring conditions would invalidate its use for attainment.

## Evidence

The exact theorem is `IntervalOrder21.exactOptimum21 : IsGreatest {s : Nat | Nonempty (IntervalColoring.Coloring 21 s)} 34`. The kernel-checked result gives $M(21)=34<W^*(21)=35$. A legal span-35 coloring would contradict the theorem.

## Triage

The order-21 theorem gives $M(21)=34<W^*(21)=35$. It resolves this instance of the published odd-order equality question.

## ASSUMED-UNVERIFIED

The documented search scope includes the pinned arXiv v1 paper, especially Theorems 1.1–1.2, Theorem 11.1 and the concluding question, and the repository's order-15 and order-19 results. Those sources leave the order-21 instance unresolved before the present proof. Completeness of the broader literature search is unverified.
