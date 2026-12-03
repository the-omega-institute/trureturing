---
slug: schmidt-tura-threshold-distance-inertia
bibkey: schmidttura2026thresholdinertia
doi: 10.48550/arXiv.2612.02794
url: https://arxiv.org/abs/2612.02794v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed
---

# Schmidt–Tura Conjecture 8.3 on two-level threshold graphs

## Problem

Conjecture 8.3 asks for an exact criterion for a connected threshold graph
with two levels to have at least two positive distance eigenvalues. In
creation order $0^a1^b0^c1^d$, let $a,b,c,d$ be arbitrary positive integers.
The conjecture asserts that the distance matrix has at least two strictly
positive eigenvalues, counted with multiplicity, if and only if
$(a,b,c,d)$ dominates entrywise one of the following tuples.
[Schmidt and Tura, arXiv:2612.02794v1, §8, PDF p. 19](https://arxiv.org/pdf/2612.02794v1#page=19)

```text
(1,1,1,9)  (1,1,2,4)  (1,1,3,3)  (1,2,1,7)  (1,3,1,6)
(1,5,1,5)  (2,1,1,5)  (3,1,1,3)  (3,3,1,1)  (4,2,1,1)
(5,1,1,2)  (5,1,5,1)  (6,1,3,1)  (7,1,2,1)  (9,1,1,1)
```

## Motivation

The criterion gives the complete two-level case of Problem 8.2, which asks
for the minimal signatures having at least two positive distance eigenvalues
at two, three and four levels. The tuple matches the source's
($(t_1,s_1,t_2,s_2)$). [Preregistration #39037](https://github.com/the-omega-institute/trureturing/issues/39037)

## Gap

The paper proves sufficiency and computes the minimal signatures with all
four entries at most 22. Necessity for arbitrary sizes remained open in that
source. The bounded literature search in the preregistration covered the
paper, the survey arXiv:2611.06981v1 (§6), and related distance-spectrum
work by Lu, Huang and Lou and by Alazemi, Anđelić, Koledin and Stanić. It
located spectral exclusions and reductions. The search found no previous
proof of the unrestricted criterion. [Preregistration #39037](https://github.com/the-omega-institute/trureturing/issues/39037)

## Route

Cell sums, followed by cumulative sums, bound the distance quadratic form
above by a four-variable form with diagonal signs $1,-1,1,1$ and four
subtracted squared consecutive differences with coefficients $2/a,1/b,2/c,1/d$.
The lift by vectors constant on each cell attains equality. This transports
the existence of a two-dimensional positive plane in both directions.
The reduced form is pointwise nondecreasing in each cell size. Eleven boxes
cover the complement of the upward closure. At each upper endpoint the
comparison form is nonpositive on a hyperplane. The reciprocal value zero
represents an unbounded upper endpoint. At each listed tuple the form
has a strictly positive plane, which persists as the sizes increase.

## Falsifier

A positive signature outside the listed upward closure whose distance matrix
has at least two positive eigenvalues would contradict necessity. A
signature in the upward closure with fewer than two would contradict
sufficiency.

## Evidence

The settling declaration is
`D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed`.
`Vertex` represents the four cells, `distanceMatrix` uses the graph's
shortest-path distances, `TwoPositive` requires two distinct positive
eigenvalue indices, and `Listed` gives the threshold disjunction. The final
cell contains a universal vertex because $d>0$, and positivity supplies
the unit lower bounds in the disjunction. The theorem's axiom closure is
`propext`, `Classical.choice` and `Quot.sound`. The module has no direct
frozen project prerequisites.

## Triage

- **Proved.** Conjecture 8.3 holds over the full positive signature range.
  The hyperplane bounds handle unbounded coordinates and the constant-cell
  lift transports the positive planes from the reduced form.
- **Proved consequence.** The fifteen tuples are pairwise incomparable.
  The upward-closure criterion therefore makes them exactly the minimal
  signatures in the two-level case of Problem 8.2.
- **Open within this settlement.** The three- and four-level classifications
  in Problem 8.2 and the order bound in Problem 8.4 remain outside the
  theorem's scope.

## ASSUMED-UNVERIFIED

Publication priority beyond the literature search recorded in #39037
remains unverified.
