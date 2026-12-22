---
slug: smarandache-2010-sphere-inclusion-9-2
bibkey: smarandache2010ninegeometry
doi: 10.48550/arXiv.1003.2153
url: https://arxiv.org/abs/1003.2153v4
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.result
---

# Smarandache's Open Problem 9.2 sphere inclusion

## Problem

Open Problem 9.2 concerns two sphere surfaces in three dimensions whose
intersection is a circle C. A line through C meets the surfaces in
“other two points” M₁ and M₂. The conjecture says that the locus of
points dividing M₁M₂ in ratio k “includes the spherical surface of center
O” and “radius OA, without the intersection circle C.” The center O
internally divides O₁O₂ with O₁O = k · OO₂. The source expressly allows any
A in C for the radius. [ArXiv v4, PDF page 11](https://arxiv.org/pdf/1003.2153v4#page=11)

## Motivation

The inclusion asks for a realizing line at every point of the candidate
sphere outside C. At such a point the line through any proposed common
point is determined. It must have a distinct other intersection with
each sphere.

## Gap

The public ARXM-30156 artifact by @aghilliotti establishes the same
symmetric counterexample. The isometry (x,y,z) ↦ (y,z,x−1) sends the centers
below to (0,0,−1) and (0,0,1), the common circle to the unit circle in z = 0,
and X = (2,0,0) to the pole (0,0,1). In the artifact's notation,
r = 1, c₁ = −1, c₂ = 1 and k = 1, so both squared radii are r² + cᵢ² = 2.
`SmarandacheSphere.symmetric_poles` excludes both poles (0,0,±1) under
strict secants and realizes both when a tangent may supply a repeated root.
[SphereLocus.lean, definitions](https://github.com/Okidoki9903/unsolved-science/blob/4c6c62a0f014d8d12c291ba3cb141cb03a51bc3f/submissions/solutions/ARXM-30156/artifacts/aghilliotti-smarandache-sphere-locus/SphereLocus.lean#L25-L40) · [symmetric_poles](https://github.com/Okidoki9903/unsolved-science/blob/4c6c62a0f014d8d12c291ba3cb141cb03a51bc3f/submissions/solutions/ARXM-30156/artifacts/aghilliotti-smarandache-sphere-locus/SphereLocus.lean#L300-L309) · [Issue #46421](https://github.com/the-omega-institute/trureturing/issues/46421)

## Route

Use triples of real Cartesian coordinates and squared Euclidean distance.
Positive squared radii correspond to positive radii via the square root.
For distinct centers, subtracting the sphere equations gives a plane
perpendicular to the line of centers. Two distinct points in its section
with the first sphere ensure a circle of positive radius. All its points
are equidistant from the division center on the line of centers.

For distinct endpoints P and Q and k > 0, the internal division point
is (P + kQ)/(1 + k). Its distances from P and Q have ratio k. A realized
candidate X therefore lies on the line through the common point A. The
claim uses all real parameters in A + t(X − A) and requires both second
intersections to differ from A.

## Falsifier

Take O₁ = (0,0,0), O₂ = (2,0,0), both squared radii equal to 2, and k = 1.
The points (1,1,0) and (1,0,1) witness the nondegenerate common circle.
The candidate sphere has center (1,0,0) and radius 1. The point
X = (2,0,0) is on it and outside C. Every common point is (1,b,c) with
b² + c² = 1. On the line from such a point A to X, the squared distance
to O₁ is 2 + 2t². The first sphere is met only at t = 0, hence at A.

## Evidence

`D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.lean` specifies the
universal inclusion as `claim : Prop` and rules it out as the frozen
theorem `result : ¬ claim`.
The proof uses the two sphere equations to derive the circle coordinates
and forces the only first-sphere intersection on the required line to
coincide with the common point.

## ASSUMED-UNVERIFIED

Broader literature completeness and historical priority remain unverified.

## Triage

Tier 1 numbered conjecture with an explicit counterexample to the
distinct-other-intersections inclusion. The local refutation is an independent
formalization of a previously published result and is excluded from newly
resolved open-problem accounting. A tangent counted with multiplicity,
the full locus, and Open Problems 9.1 and 9.3 are separate questions.
