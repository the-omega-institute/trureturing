---
slug: athanasiadis-chapoton-2026-question-4-6-shellability
bibkey: athanasiadischapoton2026preorders
doi: 10.48550/arXiv.2605.26916
url: https://arxiv.org/abs/2605.26916v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Poset/EhrhartZeta/MatrixDuality.matrix_duality
---

# Athanasiadis–Chapoton Question 4.6, shellability

## Problem

> Is the poset $P_\tau$ shellable for every preorder $\tau$ ?

This is the first clause of Question 4.6 on printed page 13. For a preorder on
a finite nonempty set $E$, the poset consists of the vectors $a\in\mathbb N^E$
with $\sum_{e\in I} a_e\le |I|$ for every downward-closed order ideal $I$.
These are the lattice points of $Q_\tau$ in Equation (2), with the
coordinatewise order. Each ground-set element has its own coordinate.
[Question 4.6](https://arxiv.org/pdf/2605.26916v1#page=13)
[Equation (2)](https://arxiv.org/pdf/2605.26916v1#page=2)

## Motivation

The frozen matrix-duality theorem counts multichains of the same lattice-point
poset at dilation one. Question 4.6 asks for the topology of the complex of
chains in this poset.

## Gap

Proposition 4.5 gives a lexicographic edge labeling after adjoining a top
when the preorder has a greatest equivalence class. The general question
includes preorders with several maximal classes. The ideal inequalities
give discrete polymatroid exchange, and recursive coatom orderings give
an alternative general route. An explicit order of the facets also needs
a rule for comparing words that end at the same point.
[Proposition 4.5](https://arxiv.org/pdf/2605.26916v1#page=12)
[Related literature](../Library/Convexity/athanasiadischapoton2026preorders.md#related-literature)

## Route

Tight ideals are closed under union and intersection. Below total weight
$|E|$, the union of all tight ideals is proper, and incrementing a coordinate
outside it preserves feasibility. Thus maximal chains take unit steps from
zero to total weight $|E|$. Their words record the successive coordinates.

Fix a coordinate enumeration and order the endpoints by decreasing
lexicographic order. Intersecting the tight ideals through the first
coordinate where an earlier endpoint is larger gives a feasible unit
transfer from a later coordinate to that coordinate. Within each endpoint
block, order words lexicographically with the possible donors to earlier
endpoints after the other letters. A descending adjacent swap or an exchange
at the last letter then gives an earlier facet sharing all but one vertex
with the later facet. The omitted vertex is absent from the prescribed
earlier facet.

## Falsifier

A finite preorder with a nonshellable order complex would refute the
assertion. A pair of facets $F$ before $G$ with no earlier witness $H$
satisfying $H\cap G=G\setminus\{z\}$ for any $z\in G\setminus F$ would
invalidate this particular order.

## Evidence

`PreorderShelling.result` proves `PreorderShelling.claim` for the order
complex on the `MatrixEhrhartZeta.Point 1` subtype. The claim gives
a strict total order on all facets and the pairwise ridge condition.
Every facet has $|E|+1$ vertices.

Björner's theorem gives Cohen–Macaulayness over the integers and every field
from pure shellability. The second clause of Question 4.6 also has a direct
Lean proof in `PreorderCohenMacaulay.result`. It uses augmented chains in each
link and proves that every cycle below the top dimension is a boundary.
[Björner, *Shellable and Cohen–Macaulay Partially Ordered Sets*](https://doi.org/10.1090/S0002-9947-1980-0570784-2)
[Issue #44309](https://github.com/the-omega-institute/trureturing/issues/44309)

## Triage

`theorem`. The construction applies to every finite nonempty preorder.
The shelling also includes the empty ground set, whose order complex has one
vertex. The Cohen–Macaulay claim follows the nonempty scope of the published
question.

### What the settlement shows

The ridge criterion restricts to the facets containing a fixed chain. Removing
that chain from the facets gives a pure shelling of its link. At each facet,
the new faces form an interval from the restriction face to the facet. A cone
at a vertex outside the restriction face fills the part of a lower-degree
cycle supported on the new faces. Induction over the shelling fills the whole
cycle. The chain argument works over a commutative ring. The two declarations
answer both clauses of Question 4.6.
[Shellability in Lean](../D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.lean)
[Cohen–Macaulayness in Lean](../D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay.lean)

## ASSUMED-UNVERIFIED

Historical priority and complete forward-citation coverage remain unverified.
