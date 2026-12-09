---
slug: bose-2026-triangle-containment-arbitrary-rotation
bibkey: bose2026containment
doi: 10.48550/arXiv.2611.08835
url: https://arxiv.org/abs/2611.08835v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Polygons/TrianglePairContainment.exists_generalPosition_exact_pair_intersections
---

# Triangle containment under arbitrary rotations

## Problem

Prosenjit Bose, Bobby Miraftab and Tyler Tuttle, *Containment Problems in Convex Sets*, arXiv:2611.08835v1, §8, printed p. 21, ask the following immediately after recalling their triangle bound with an additional half-turn.

> One avenue for future work is to consider what happens when we are allowed to rotate C by any angle.

The triangle case asks what additional-point guarantee survives when the allowed copies of a fixed triangle include every rotation as well as positive uniform scaling and translation. [Source §8](https://arxiv.org/pdf/2611.08835v1#page=21)

For every fixed nondegenerate filled triangle $T\subset\mathbb R^2$ and every integer $n\ge 2$, there exists a set $P$ of exactly $n$ points such that no three are collinear, no line through two distinct points of $P$ is parallel to an edge of the original $T$, and

$$
\forall p,q\in P,\ p\ne q\ \Longrightarrow\
\exists \lambda>0,\ R\in SO(2),\ t\in\mathbb R^2,\quad
P\cap(\lambda RT+t)=\{p,q\}.
$$

All pair witnesses use the same point set $P$. In particular the universal guarantee of additional points is exactly zero, even under the original edge-direction restriction.

## Motivation

Theorem 15 of the source assumes that $T$ contains the origin in its interior, that $T'$ is its rotation about the origin by $\pi$, and that no two points of the $n$-point set lie on a line parallel to an edge of $T$. It guarantees a pair for which every homothet of either $T$ or $T'$ that contains the pair contains at least $(1/768-o(1))n$ other points. The arbitrary-rotation family includes those two orientations and admits the construction below for every nondegenerate triangle, including those satisfying the origin hypothesis. [Theorem 15, p. 16](https://arxiv.org/pdf/2611.08835v1#page=16)

## Gap

The bounded literature screen associated with [issue #41983](https://github.com/the-omega-institute/trureturing/issues/41983) examined the preprint, its cited work on fixed homothets and ellipsoids, title and identifier searches in the project, and the OpenAlex citing-work record. It located no prior resolution of the arbitrary-rotation triangle question. The referenced fixed-homothet and ellipsoid papers address related containment settings. [Abellanas et al.](https://doi.org/10.1007/PL00009296) · [Bárány and Larman](https://doi.org/10.1007/BF02187798) · [OpenAlex record](https://openalex.org/W7225640349)

## Route

Choose and orient a longest side of $T$ so that a direct similarity takes its endpoints to $(0,0)$ and $(1,0)$ and its remaining vertex to $(a,b)$ with $b>0$. Both other side lengths are at most one in these coordinates, so $0<a<1$.

Take $p_i=(i,\varepsilon i^2)$ for $0\le i<n$, where $\varepsilon>0$ is small enough that $2(n+1)b\varepsilon<a$. Also require $2(n+1)\varepsilon$ to be smaller than every positive finite slope of an original edge, when any such slopes exist. There are only three edge directions. Every secant has strictly positive slope $m=\varepsilon(i+j)<2(n+1)\varepsilon$ for $i<j$. Thus the secants avoid every original edge direction, including vertical, horizontal and negative-slope directions. The points are distinct and no triple is collinear, since successive secants through three ordered indices have distinct slopes.

For $i<j$, let $v=p_j-p_i$ and let $J$ be counterclockwise rotation through $\pi/2$. Apply the direct similarity of the normalized triangle taking its base to $p_ip_j$. The apex becomes $r=p_i+av+bJv$. Its horizontal coordinate satisfies

$$
\frac{r_x-(p_i)_x}{(p_j)_x-(p_i)_x}=a-bm\in(0,1).
$$

The entire filled image lies in the closed vertical strip between the endpoints and on or above their base line. A sample point with index outside $[i,j]$ lies outside the strip. For $i<k<j$, its vertical difference from the base line is $\varepsilon(k-i)(k-j)<0$. These strict exclusions establish the exact intersection, including boundary membership. Composing the similarities gives a positive scale, rotation and translation of the original triangle. Reversing the pair order preserves the intersection.

## Falsifier

The construction would fail if a nondegenerate triangle and size $n\ge 2$ admitted no single sample satisfying all the conditions, or if the prescribed shallow-parabola sample had a collinear triple, a secant parallel to an original side, or an additional sample point in a pair's filled similarity image. The uniform choice of $\varepsilon$ must work for all pairs simultaneously. An intermediate index must lie strictly below its base, and an exterior index must lie strictly outside the strip.

## Evidence

The compiled local endpoint `ConvexContainment41983.exists_generalPosition_exact_pair_intersections` in `.lake/convex-containment-41983/Endpoint.lean` assumes noncollinearity of $\{x,y,z\}$ in $\mathbb C$ and $2\le n$. It returns one injective $p:\operatorname{Fin}(n)\to\mathbb C$, noncollinearity of each triple of distinct indices, and $p_j-p_i\ne r\,d$ for every distinct pair, each $d\in\{y-x,z-y,x-z\}$ and every real $r$. For each distinct pair it supplies a positive real scale, `Circle` rotation and complex offset whose image of `convexHull ℝ ({x, y, z} : Set ℂ)` intersects `Set.range p` in exactly $\{p_i,p_j\}$.

The endpoint compilation and import check report the axiom closure `propext`, `Classical.choice` and `Quot.sound`. The endpoint's intersection equality supplies the upper bound of zero and nonnegativity of the number of additional points supplies the matching lower bound. The geometric construction proves the unbounded result. The research screen also reports an independent exact-arithmetic check of 198 pair placements across three 12-point examples.

The staged canonical source `D5/S3/Geometry/Polygons/TrianglePairContainment.lean` contains `D5.S3.Geometry.Polygons.TrianglePairContainment.exists_generalPosition_exact_pair_intersections` with the same statement. Its compiled artifact is present in the staging area. The motivation GID refers to this declaration and requires its frozen membership at integration. The Blueprint resolution binding remains pending.

## Triage

Tier 1, theorem-level answer to the explicitly posed triangle extension in §8. The admission basis is `open-problem-resolution` under [#41983](https://github.com/the-omega-institute/trureturing/issues/41983). The compiled local theorem establishes existence of the same general-position sample for all pairs and every finite size $n\ge 2$ with the original edge-direction avoidance. The arbitrary-rotation guarantee of additional points is zero. The conclusion concerns the triangle case of the future-work question. Other convex bodies and other variants listed in §8 remain outside this settlement.

## ASSUMED-UNVERIFIED

Worldwide novelty remains unverified beyond the bounded literature screen. The staged canonical D5 declaration is identified above. The Blueprint resolution binding and freeze status await integration, including confirmation of the motivation GID's required frozen membership.
