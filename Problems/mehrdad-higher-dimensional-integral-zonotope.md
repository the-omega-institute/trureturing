---
slug: mehrdad-higher-dimensional-integral-zonotope
bibkey: mehrdad2026minimum
doi: null
url: https://arxiv.org/html/2611.18633v1#S7.SS2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Lattices/FourGridCollinearTriples
---

# Integral generator representations in higher-dimensional zonotopes

## Problem

Mehrdad asks whether the undoubled primitive-direction zonotope has integral generator representations in higher dimensions. Take the primitive integer directions in the box of sup norm at most the radius $n$. Choose the sign whose first nonzero coordinate is positive. The segment along $d$ has coefficient bound $\lfloor n/\|d\|_\infty\rfloor$. The question asks whether every lattice point admitting bounded real coefficients also admits bounded integer coefficients. [Mehrdad, §7.2](https://arxiv.org/html/2611.18633v1#S7.SS2) · [Lean4Human AF0B](https://lean4human.org/problems/L4H-20261211-231633-AF0B-HigherDimensionalZonotopeIntegralRepresentation)

## Motivation

The planar representation theorem gives a way to choose neighboring points in each generator direction. A higher-dimensional test can also use exact conditions on integer coordinates. The existing four-point lattice grid formalization uses coordinatewise arithmetic and parity conditions to describe its finite configurations. The conditions here constrain all box vectors on a supporting face. [FourGridCollinearTriples.lean](../D5/S3/Arith/Lattices/FourGridCollinearTriples.lean)

## Gap

The planar proof and the radius-one numerical check in dimension three leave the higher-dimensional question open in the paper. The construction below applies to each dimension at least seven at radius two and every radius at least four. [Paper](https://arxiv.org/pdf/2611.18633v1#page=17)

## Route

Let $q=2\lfloor n/2\rfloor$. In the stated range $q>0$, $q\le n<2q$ and $2n<3q$. The box and capacities use $n$. In the first seven coordinates choose a linear functional whose zero set in the box imposes
$$a_0+a_3=a_1+a_2,\qquad a_0+a_1=2qa_4,\qquad a_0+a_2=2qa_5,\qquad 2a_0=q(a_4+a_5+a_6).$$
Additional coordinates vanish. The functional encodes the conditions with successive powers of a radix larger than the absolute value of each residual. To form a maximizing integral corner, take each direction of positive height at its bound and each other direction at zero.

The directions $(q,q,q,q,1,1,0)$, $(q,q,-q,-q,1,0,1)$ and $(q,-q,q,-q,0,1,1)$ all have height zero and capacity one. Extend them by zeros in larger dimension. Half their sum is the lattice increment $(3q/2,q/2,q/2,-q/2,1,1,1)$ with the same zero extension.

## Falsifier

Write $x=q(a_4+a_5)-a_0$, $y=a_0-qa_5$ and $z=a_0-qa_4$. All three pair sums are multiples of $q$. The first four coordinate bounds give $|x|+|y|+|z|\le n$. A nonzero pair sum has magnitude at least $q$. The other two divisibilities imply that twice the remaining variable is divisible by $q$. If that variable were nonzero, the sum of absolute values would be at least $3q/2$, exceeding $n$. When the three pair sums all vanish, the total is zero. Every direction on the face therefore has first coordinate divisible by $q$.

The maximizing property fixes all coefficients at nonzero height. An integral representation would yield a first-coordinate increment in $q\mathbb Z$. The midpoint has first-coordinate increment $3q/2$, a nonmultiple of $q$.

## Evidence

The Lean declaration constructs a bounded real representation and rules out every bounded integer representation. Its dimension-seven, radius-two specialization refutes the exact original platform proposition. [Lean source](../D5/S3/Geometry/Polygons/MehrdadIntegralZonotope.lean) · [Blueprint](../Blueprint/D5/S3/Geometry/Polygons/MehrdadIntegralZonotope.md)

## Triage

### What the settlement shows

The failure mechanism is a divisibility restriction within a maximizing face. The original theorem for planar zonotopes remains applicable in dimension two. The separate bounds for core sizes in §7.2 have independent proofs. [Source, §7.2](https://arxiv.org/html/2611.18633v1#S7.SS2)

## ASSUMED-UNVERIFIED

The construction leaves radii one and three open. At radius three, the vector $(3,1,1,-1,1,1,1)$ obeys these four equations with $q=2$ and violates the face divisibility. The smallest dimension with a counterexample remains open.
