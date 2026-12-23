---
slug: roldan-2026-taeuber-arp-conjecture-63
bibkey: roldan2026taeuberarp
doi: null
url: https://arxiv.org/abs/2612.12915v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Polygons/Roldan/Main.roldan_three_piece_defect_minimum
---

# Roldán's exact three-piece defect formula

## Problem

In Conjecture 6.3, Érika Roldán asks for the least defect $D_3(n)$ of a regular triangular-lattice hexagon of integer side length $n\ge2$, partitioned into exactly three pairwise noncongruent convex polyiamonds. The defect is the largest piece area minus the smallest, with area measured in elementary lattice triangles. Write $x_-=\lfloor n\sqrt3\rfloor$ and $x_+=x_-+1$. The conjecture and the convention immediately preceding it give
$$
D_3(n)=
\begin{cases}
\mathrm{II}(x_-), & n=2,3,\\
\min\bigl(\mathrm{II}(x_-),\mathrm{II}(x_+),\mathrm{I}(x_-,x_+)\bigr), & n\ge4.
\end{cases}
$$
At $n=2,3$ one has $x_+=2n$. The source explicitly omits both $\mathrm{II}(x_+)$ and $\mathrm{I}(x_-,x_+)$. The minima at these orders are $6$ and $8$, respectively. [Conjecture 6.3 and its preceding convention](https://arxiv.org/html/2612.12915v1#S6.Thmtheorem3)

## Motivation

The hexagon has $6n^2$ elementary triangles, so the equal-area target for each piece is $2n^2$. A chord piece of $x-n$ strips has area $x^2-n^2$, hence deviation $x^2-3n^2$ from that target. The source's $\mathrm{I}(x,y)$ is the spread of $(x^2-n^2,\ y^2-n^2,\ 8n^2-x^2-y^2)$ for a full-chord partition. Its $\mathrm{II}(x)$ minimizes the spread over second cuts after a chord of length $x$ in a T-partition, ignoring congruence in this auxiliary minimization. For $n<x<2n$, let $\rho$ be the distance from $x-n$ to the nearest multiple of four and set $L=(3n-x)\rho$. Lemma 6.4 gives $\mathrm{II}(x)=\max\{L,(3|x^2-3n^2|+L)/2\}$. [Lemma 6.4](https://arxiv.org/html/2612.12915v1#S6.Thmtheorem4)

## Gap

The source gives the partition structure in Theorem 1, the T-partition second-cut formula in Lemma 6.4, and exact values in particular orders. It poses the uniform minimum as Conjecture 6.3. The uniform proof needs a lower bound for all admissible partitions and a witness whose three pieces satisfy pairwise noncongruence. [Theorem 1](https://arxiv.org/html/2612.12915v1#Thmmainthm1) · [Conjecture 6.3](https://arxiv.org/html/2612.12915v1#S6.Thmtheorem3)

## Route

The Lean partition consists of three nonempty finite sets of elementary triangular cells, pairwise disjoint as cell sets and covering the hexagon. The union of closed triangles for each piece is convex. In axial coordinates the hexagon is cut out by $|a|,|b|,|a+b|\le n$, and $(a,b)\mapsto(a+b/2,\sqrt3\,b/2)$ identifies the axial squared-distance form with Euclidean squared distance. Thus the congruence test quantifies over all Euclidean plane isometries, including reflections. Cell counts give areas in the source's units.

The interface argument derives two-chord or Y geometry from the partition. It uses the presence or absence of an interior triple point and checks the six incident cells in the interior case. The resulting lower bound covers the Y case and the two-chord cases, including half-hexagon and larger chord pieces. The arithmetic comparison handles the other chord lengths through the same defect bounds.

The best second cut at each displayed T length gives pairwise noncongruent pieces, as certified by side counts and lengths. For $n\ge4$, opposite parallel chords of lengths $x_-$ and $x_+$ realize the full-chord term, with noncongruence certified by maximum spans. Every retained term therefore has an admissible witness, so a partition attains their minimum.

## Falsifier

An admissible partition at any integer $n\ge2$ with defect strictly below the displayed value would contradict the lower bound. At any such order, the absence of an admissible partition with exactly the displayed defect would contradict attainment.

## Evidence

The settling declaration is `D5/S3/Geometry/Polygons/Roldan/Main.roldan_three_piece_defect_minimum`. Its `IsLeast` statement ranges over integer spreads of the three cell counts under `Pieces.Partitions` and `Pieces.Noncongruent`. Its right-hand value is `candidate n k / 2` for $k=\lfloor n\sqrt3\rfloor$. The internal functions `tDefect` and `fullDefect` compute twice the corresponding source defects. The attainment proof identifies the selected candidate with twice an actual integer cell-count spread, so the division returns the exact defect in source units.

## Triage

The theorem supplies an attained minimum for every $n\ge2$ in the model of Conjecture 6.3. The scope is the three-piece exact-value question. [Project issue #42136](https://github.com/the-omega-institute/trureturing/issues/42136) · [Library citation](../Library/Convexity/roldan2026taeuberarp.md)

## ASSUMED-UNVERIFIED

The literature scope covers the pinned v1 source and the bounded project-side title and identifier screen associated with #42136. Later versions, independent resolutions outside that screen, and publication priority remain unverified.
