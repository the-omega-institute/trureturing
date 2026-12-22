---
slug: smarandache-skew-sphere-locus
bibkey: smarandache2010ninegeometry
doi: 10.48550/arXiv.1003.2153
url: https://arxiv.org/abs/1003.2153v4
triage: theorem
motivation_gids:
  - D5/S3/Geometry/SphereGeneralPosition.exists_on_sphere_avoiding_affine_subspaces
---

# Smarandache's Open Problem 9.2, the skew-line locus

## Problem

The last sentence of Open Problem 9.2 asks “The locus has to be investigated for the case when M1M2 and O1O2 are in different planes.” Here the constructing line and the line through the centers share no affine plane. The question uses the two spherical surfaces and their common circle $C$. [Smarandache, arXiv:1003.2153v4, PDF page 11](https://arxiv.org/pdf/1003.2153v4#page=11)

For every pair of spheres in real Euclidean three-space with distinct centers $c_1,c_2$ and a positive-radius common circle, and every real $k>0$, choose any $b\in C$. Put $O=c_1+\frac{k}{1+k}(c_2-c_1)$, $R=|b-O|$ and $e=(c_2-c_1)/|c_2-c_1|$. For each anchor $A\in C$ and line through $A$ skew to the axis, require second intersections $M_1,M_2$ on their respective spheres with $M_1\ne A$, $M_2\ne A$ and $M_1\ne M_2$. Take the point $X$ strictly between $M_1$ and $M_2$ with $|M_1-X|=k|X-M_2|$. Determine the locus of all such $X$.

## Motivation

The reverse construction must choose a point on a sphere section while avoiding tangencies and a common affine plane. The frozen `SphereGeneralPosition.exists_on_sphere_avoiding_affine_subspaces` gives a related finite avoidance result on sphere patches. The locus proof constructs anchors on the specific common circle and enforces the line–sphere constraints directly.

## Gap

The paper reduces the coplanar construction to a planar problem and separately asks for the skew locus. The preregistration identifies this clause, gives the exact proposed locus, and records searches that found no identified settlement of it. The earlier inclusion conjecture in the same paragraph has a separate preregistration. [Skew question #46423](https://github.com/the-omega-institute/trureturing/issues/46423) · [Inclusion question #46421](https://github.com/the-omega-institute/trureturing/issues/46421)

## Route

Translate by $O$. The squared-distance equations show that the two sphere surfaces meet in an axial-height slice with fixed orthogonal radius. An intersection with two distinct points forces positive orthogonal radius in that slice, and such a circle supplies two distinct points. Both original sphere radii are positive because their surfaces each contain two distinct points.

`Skew` tests linear independence of $c_2-c_1$, $A-c_1$ and the line direction $u$. Any affine plane containing both lines contains $c_1$ and all three displacements in its direction space. If the three vectors are dependent, a plane through $c_1$ containing their span contains both lines. With $u\ne 0$, the nonzero, unequal line parameters are exactly the three point disequalities in the construction. The line–sphere quadratic has a unique nonzero root whenever a second intersection exists. For distinct endpoints the parameter $k/(1+k)$ lies strictly between zero and one and is equivalent to the stated internal distance ratio.

The ratio point of the two second intersections is the reflection of the anchor across the plane through $O$ perpendicular to $u$. Its distance to $O$ is therefore $R$, and the skew line excludes the entire axis. To attain a target on $C$, take the target as anchor and choose a skew direction perpendicular to its displacement from $O$ with nonzero axial component. The reflection fixes that anchor while both second intersections remain strict. For a nonaxial target off $C$, choose a common-circle anchor with nonzero component normal to the axis–target plane. Of three candidate in-plane components, each tangency excludes at most one. The target and anchor have different axial heights, so the two second roots are distinct.

## Falsifier

A valid construction producing a point at the wrong radius or at either pole would refute the forward implication. A nonaxial point of the radius-$R$ sphere with no strict skew realization would refute the reverse implication, including when that point lies on $C$.

## Evidence

`D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus.result` gives both implications in an arbitrary real three-dimensional inner-product space. Its two witness constructions cover the common circle and the rest of the sphere away from the poles. The Lean proof excludes both poles and uses the two distinct common points as the nondegeneracy certificate. The forecasts made before the project probe are filed with the preregistration. [Forecasts](https://github.com/the-omega-institute/trureturing/issues/46423#issuecomment-7936622627)

## Triage

Tier 1. The single `Proved` claim is for the published skew subquestion. The locus is the sphere of radius $R$ centered at $O$ with both axial poles removed. The canonical declaration is a candidate for first freeze under `open-problem-resolution`.

## ASSUMED-UNVERIFIED

Literature completeness and historical priority remain unverified. The OpenAlex record reported three citing works and returned HTTP 429 for the list. Court's 1933 article could be identified by DOI, while its relevance to the exact skew clause remains unverified without full text. [Literature scope in #46423](https://github.com/the-omega-institute/trureturing/issues/46423) · [Court article metadata](https://doi.org/10.1080/00029890.1933.11987437)
