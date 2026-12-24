---
bibkey: dembowski1968finitegeometries
authors: Peter Dembowski
year: 1968
title: Finite Geometries
doi: null
url: https://link.springer.com/book/10.1007/978-3-642-85820-6
claim: Chapter I presents the coordinate model of finite affine and projective geometries, including lines over finite fields and their elementary incidence properties. Section 3.3 states the congruence for the number of absolute points of a correlation of a finite projective plane.
strata_touched:
  - D5/S3/Geometry/FiniteGeometry/AffinePlaneLines
  - D5/S3/Geometry/FiniteGeometry/PolarityAbsolutePoints
  - D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements
license: citation-only
triage: anchor
---

# Finite affine planes in coordinates

## Verified source

Peter Dembowski, *Finite Geometries*, Springer-Verlag, 1968, Chapter I.
The chapter develops the standard coordinate construction over a finite field:
nonvertical lines are graphs of affine functions and vertical lines form the
remaining parallel class.

Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., §1.1, gives a
parallel coordinate presentation and is a secondary locator for the same
elementary incidence facts.

## Verified locator

- https://link.springer.com/book/10.1007/978-3-642-85820-6

Section 3.3, pages 151-153, was read. It treats correlations and polarities of finite
projective planes. Result 1 on page 152 states that every correlation of a plane
of order n = m*s^2, with m square-free, has a number of absolute points congruent
to 1 modulo m*s, equation (3), and that a polarity has n+1+2r*sqrt(n) of them for
some integer r at least 0, equation (4). Both equations are credited to R. W. Ball,
*Dualities of finite projective planes*, Duke Mathematical Journal 15 (1948),
929-940, and to Hoffman, Newman, Straus and Taussky (1956), whose texts were not
read here. Result 7 on page 153 gives q+1 or q*sqrt(q)+1 absolute points for a
polarity of the desarguesian plane of order q.

## Relation to the Lean module

The module `AffinePlaneLines` fixes the concrete coordinate model
`y = m * x + b` and `x = c`. Its `Option F` equivalence counts the lines
through a point, while the two-point theorem proves the standard uniqueness
property by field algebra. The source is cited for the classical geometric
model; the Lean file supplies the machine-checked coordinate proof.
