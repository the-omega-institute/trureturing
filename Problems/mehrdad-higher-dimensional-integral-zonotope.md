---
slug: mehrdad-higher-dimensional-integral-zonotope
bibkey: mehrdad2026minimum
doi: null
url: https://arxiv.org/html/2611.18633v1#S7.SS2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Lattices/FourGridCollinearTriples
---

# Integral generator representations at positive even radii

## Problem

Mehrdad asks whether the undoubled primitive-direction zonotope has integral generator representations in higher dimensions. Take the primitive integer directions in the box of sup norm at most the radius $n$. Choose the sign whose first nonzero coordinate is positive. The segment along $d$ has coefficient bound $\lfloor n/\|d\|_\infty\rfloor$. The question asks whether every lattice point admitting bounded real coefficients also admits bounded integer coefficients. [Mehrdad, §7.2](https://arxiv.org/html/2611.18633v1#S7.SS2) · [Lean4Human AF0B](https://lean4human.org/problems/L4H-20261211-231633-AF0B-HigherDimensionalZonotopeIntegralRepresentation)

## Motivation

The planar representation theorem gives a way to choose neighboring points in each generator direction. A higher-dimensional test can also use exact conditions on integer coordinates. The existing four-point lattice grid formalization uses coordinatewise arithmetic and parity conditions to describe its finite configurations. The conditions here constrain all box vectors on a supporting face. [FourGridCollinearTriples.lean](../D5/S3/Arith/Lattices/FourGridCollinearTriples.lean)

## Gap

The planar proof and the radius-one numerical check in dimension three leave the higher-dimensional question open in the paper. The construction below applies to each dimension at least seven and all positive even radii. [Paper](https://arxiv.org/pdf/2611.18633v1#page=17)

## Route

In the first seven coordinates, choose a linear functional whose zero set in the integer box imposes
$$a_0+a_3=a_1+a_2,\qquad a_0+a_1=2na_4,\qquad a_0+a_2=2na_5,\qquad 2a_0=n(a_4+a_5+a_6).$$
Additional coordinates vanish on this zero set. The functional encodes these conditions with successive powers of a radix larger than the absolute value of each possible residual. To form a maximizing integral corner, take each direction of positive height at its bound and each other direction at zero.

The directions $(n,n,n,n,1,1,0)$, $(n,n,-n,-n,1,0,1)$, and $(n,-n,n,-n,0,1,1)$ all have height zero and capacity one. Extend them by zeros in larger dimension. Half of their sum is the lattice increment $(3n/2,n/2,n/2,-n/2,1,1,1)$ with the same zero extension.

## Falsifier

The fourth equation gives the third divisibility condition needed in addition to the first two pair sums. Write $x=n(a_4+a_5)-a_0$, $y=a_0-na_5$, and $z=a_0-na_4$. All three pair sums are multiples of $n$. The first four coordinate bounds give $|x|+|y|+|z|\le n$. A nonzero pair sum consumes the whole bound, forcing the remaining variable to vanish. If all three pair sums vanish then the total is zero. Thus every direction on the face has first coordinate divisible by $n$.

The maximizing property fixes all coefficients at nonzero height. An integral representation of the chosen point would then give an increment with first coordinate divisible by $n$, whereas $3n/2$ is not divisible by $n$ for positive even $n$.

## Evidence

The Lean declaration constructs a bounded real representation and rules out every bounded integer representation. Its dimension-seven, radius-two specialization refutes the exact original platform proposition. [Lean source](../D5/S3/Geometry/Polygons/MehrdadEvenRadiusZonotope.lean) · [Blueprint](../Blueprint/D5/S3/Geometry/Polygons/MehrdadEvenRadiusZonotope.md)

## Triage

### What the settlement shows

The failure mechanism is a divisibility restriction within a maximizing face. The original theorem for planar zonotopes remains applicable in dimension two. The separate bounds for core sizes in §7.2 have independent proofs. [Source, §7.2](https://arxiv.org/html/2611.18633v1#S7.SS2)

## ASSUMED-UNVERIFIED

The smallest admissible radius and dimension and the scope at odd radii remain open under this proof.
