---
bibkey: bose2026containment
authors: Prosenjit Bose, Bobby Miraftab, Tyler Tuttle
year: 2026
title: Containment Problems in Convex Sets
doi: 10.48550/arXiv.2611.08835
url: https://arxiv.org/abs/2611.08835v1
claim: Section 8 asks about extending triangle containment to arbitrary rotation angles in addition to scaling and translation.
strata_touched:
  - D5/S3/Geometry/Polygons/TrianglePairContainment
license: citation-only
triage: anchor
---

## Verified locator

- [DOI 10.48550/arXiv.2611.08835](https://doi.org/10.48550/arXiv.2611.08835) · [arXiv v1](https://arxiv.org/abs/2611.08835v1). The registered DOI, title, authors and version agree with the archived preprint. [DataCite metadata](https://api.datacite.org/dois/10.48550/arXiv.2611.08835)
- The definition of homothet and the containment problem appear in §1, printed p. 2. [arXiv v1, p. 2](https://arxiv.org/pdf/2611.08835v1#page=2)
- Theorem 15 appears on printed p. 16. The future-work question appears in §8, printed p. 21. [Theorem 15](https://arxiv.org/pdf/2611.08835v1#page=16) · [Section 8](https://arxiv.org/pdf/2611.08835v1#page=21)
- Archived PDF SHA-256 `d07a38208259d23ec2eea26399936a496eb093dd5d31bd5018e70d374dbc46fa`.

## Source scope

Theorem 15 assumes that the origin is in the interior of a triangle $T$, and that no two points of the $n$-point set $P$ lie on a line parallel to an edge of $T$. With $T'$ the rotation of $T$ about the origin by $\pi$, it guarantees a pair $p,q$ of $P$ such that every homothet of either $T$ or $T'$ containing both points contains at least $(1/768-o(1))n$ other points of $P$. Thus the permitted orientations are $0$ and $\pi$.

Section 8 recalls the triangle bound with a half-turn and then asks, “One avenue for future work is to consider what happens when we are allowed to rotate C by any angle.” The triangle case of this question is the subject of [issue #41983](https://github.com/the-omega-institute/trureturing/issues/41983).

## Mathematical consequence

For every fixed nondegenerate filled triangle $T$ and every integer $n\ge 2$, there exists one $n$-point set $P$ with no three collinear and no secant parallel to any original edge of $T$, such that for every distinct $p,q\in P$ there are $\lambda>0$, a planar rotation $R$ and a translation $t$ satisfying

$$
P\cap(\lambda R T+t)=\{p,q\}.
$$

The universal guarantee of additional points under arbitrary rotations is therefore exactly zero for every such triangle and $n$. The construction is a repository result resolving the triangle case of the future-work question. [Problem dossier](../../Problems/bose-2026-triangle-containment-arbitrary-rotation.md)

The frozen theorem `D5.S3.Geometry.Polygons.TrianglePairContainment.exists_generalPosition_exact_pair_intersections` resolves this triangle case. [Blueprint](../../Blueprint/D5/S3/Geometry/Polygons/TrianglePairContainment.md) · [Freeze record](../../Golden/Frozen/state/D5/S3/Geometry/Polygons/TrianglePairContainment.lean.json)
