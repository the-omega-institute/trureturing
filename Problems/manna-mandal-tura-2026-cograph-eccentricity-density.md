---
slug: manna-mandal-tura-2026-cograph-eccentricity-density
bibkey: mannamandaltura2026cographeccentricity
doi: 10.48550/arXiv.2611.06981
url: https://arxiv.org/html/2611.06981v1#S14.Thmtheorem3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraCographDistanceGapRefutation.P4Free
  - D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraCographDistanceGapRefutation.distanceMatrix
---

# Eccentricity eigenvalue density of connected cographs

## Problem

Pallabi Manna, Santanu Mandal and Fernando C. Tura, *The Spectral Theory of
Cographs: A Survey, Organized by Graph Matrix*, arXiv:2611.06981v1,
Open Problem 14.3 (Eccentricity), asks to “determine the sharp eigenvalue-free
interval on the negative side, between −1−√2 and −2, for cographs and for
C-graphs.” This dossier addresses the interval for general connected cographs.
[Published question](https://arxiv.org/html/2611.06981v1#S14.Thmtheorem3) ·
[Registered formulation](https://github.com/the-omega-institute/trureturing/issues/42739)

### Statement echo

For all real a,b with −4 < a < b < −2, there exist a finite vertex type V,
a simple graph G on V, a real λ and a real vector v on V such that G is
connected and induced-P₄-free, a < λ < b, v ≠ 0, and both E_max(G)v = λv
and E_min(G)v = λv. The maximum rule is the explicit definition in §2 of
the survey. The minimum rule is the corresponding standard eccentricity
matrix in the registered question. Both equations use the very same G, λ
and v. In Lean, Fintype V supplies finiteness, SimpleGraph supplies simplicity,
Connected supplies connectedness, and P4Free excludes embeddings of the
native four-vertex path. Matrix.mulVec is the finite matrix-vector action.
The Boolean false selects E_max and true selects E_min.
[Survey definition](https://arxiv.org/html/2611.06981v1#S2.p1.3) ·
[Standard definition](https://arxiv.org/html/2509.16657v1#S1.Ex3)

## Motivation

The interval (−1−√2,−2) lies inside (−4,−2). Density throughout the larger
interval rules out every nonempty open eigenvalue-free subinterval of
the published band for general connected cographs.

## Gap

The survey's Theorem 7.1 uses the maximum rule for its decomposition of
the eccentricity matrix. In the minimum rule the entries between
dominating and nondominating vertices are one. An argument for the
negative band must account for this difference.
[Theorem 7.1](https://arxiv.org/html/2611.06981v1#S7.Thmtheorem1)

## Route

For positive integers r,s, set X = K₁ ∨ (sK₁ ⊔ rK₂) and
G = K₁ ∨ (X ⊔ X). The outer singleton is adjacent to every other
vertex. Disjoint union preserves induced-P₄-freeness because P₄ is
connected. Addition of a universal vertex preserves it because each
vertex of P₄ has a nonneighbor. The matching and isolates have maximum
degree one.

Every vertex of a copy has eccentricity two, witnessed by any vertex
of the opposite copy. The outer singleton has eccentricity one.
With the outer singleton last, both matrices have identical diagonal
copy blocks B = 2(J−I−A(X)), cross-copy blocks 2J, and a constant
outer row on the two copies. That constant is zero for the maximum
rule and one for the minimum rule. Hence both matrices send (u,−u,0)
to (−2(I+A(X))u, 2(I+A(X))u, 0).

The adjacency polynomial for the three cells of X is
f(x) = x²(x−1)+s(1−x)−2rx. At a root x in (0,1) the cell values
(x(x−1),x−1,x) give a nonzero adjacency eigenvector. For 0<c<d<1,
let α=2c/(1−c), β=2d/(1−d). Then α<β. Choose a positive natural
r with r(β−α)>2 and set s=⌊rα+1⌋+1. The inequalities
rα+c²<s≤rα+2<rβ give f(c)>0>f(d). Continuity yields a strict
root x∈(c,d). The common eccentricity eigenvalue is −2−2x.
Taking c=(−2−b)/2 and d=(−2−a)/2 proves the claim.

## Falsifier

A four-vertex induced path, an incorrect native distance or eccentricity,
a failure of the strict interpolation signs, or a zero lifted vector
would invalidate the construction. The Lean proof treats each of these
obligations for the quantified interval.

## Evidence

The settling module is
`D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.lean`.
Its theorem `result : claim` establishes the complete statement echo.
It uses the native graph distance and eccentricity, with the existing
`P4Free` predicate and `distanceMatrix` definition.

The source registration observes the lower endpoint a in the strict
inequality a < λ. Replacing that readout by the constant −2 makes
the interval empty, while the actual readout depends on a. The
registration retains connectedness, induced-P₄-freeness, the shared
nonzero vector and both matrix equations. Its continuation is unknown.

## Triage

### What the settlement shows

| Finding | Mathematical evidence |
| --- | --- |
| Every strict subinterval of (−4,−2) contains a common eigenvalue of the maximum and minimum eccentricity matrices of a finite connected cograph | `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.result` |
| The survey's negative band admits no nonempty open eigenvalue-free subinterval for all connected cographs | Consequence by inclusion of (−1−√2,−2) in (−4,−2) |
| The C-graph interval and classification by the eccentricity spectrum | The survey cites Ashokan–Chithra's exclusion of (−1−√2,−2) ∪ (−2,0) from the minimum-rule eccentricity spectrum of C-graphs with 2k cells, k ≥ 2, and final cell size α₂ₖ ≥ 2. Open Problem 14.3 asks for a sharp C-graph interval and a characterization of connected cographs determined by their eccentricity spectrum. [Survey Theorem 7.3](https://arxiv.org/html/2611.06981v1#S7.Thmtheorem3) · [Ashokan–Chithra Corollary 4.3](https://arxiv.org/html/2509.16657v1#S4.Thmtheorem3) |

The antisymmetric copy coordinates remove the contribution of the
outer vertex under both matrix rules, so the eigenvalue interpolation
extends uniformly to both definitions.

## ASSUMED-UNVERIFIED

Completeness of the literature search beyond the inspected articles and
the literature screen recorded in #42739 is unverified.
