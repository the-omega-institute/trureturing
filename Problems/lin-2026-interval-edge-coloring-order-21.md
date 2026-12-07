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

## Route

The refined even event cuts retain widths $0\le b_x\le\min(x,21-x)$. A vertex in the difference of the entered and exited sets is active throughout an overlapping window. Simplicity injects the window's colors into distinct neighbors, yielding both caps of Theorem 11.1. Integer comparison bounds the endpoint value $H=C(21)$ between 50 and 55. The potential $Z_x=2x-C(x)$ satisfies the scalar bounds, adjacent width inequalities, triangular second differences and window inequalities in the Lean profile.

Fourteen boxes suffice to exclude all profiles. In each box the first two passes visit the cuts alternately ascending and descending. The four windows are $[3,13],[4,14],[7,17],[8,18]$. Each equality between consecutive literal boxes is checked by kernel reduction, and a contradictory lower and upper bound is reached within four sweeps. The branch intervals cover all allowed widths, including zero.

The 152-edge order-19 witness is lifted by shifting colors by three and gluing a four-clique along the first edge, which adds five edges. The shared list checker gives a span-34 coloring. Initial palette truncation excludes every larger span.

## Evidence

The exact theorem is `IntervalOrder21.exactOptimum21 : IsGreatest {s : Nat | Nonempty (IntervalColoring.Coloring 21 s)} 34`. The kernel-checked result gives $M(21)=34<W^*(21)=35$. A legal span-35 coloring would contradict the theorem.

The bounded literature screen supports attribution of the published question and bounds. Completeness of the literature screen remains ASSUMED-UNVERIFIED.
