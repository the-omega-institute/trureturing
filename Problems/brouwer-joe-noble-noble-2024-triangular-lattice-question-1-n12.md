---
slug: brouwer-joe-noble-noble-2024-triangular-lattice-question-1-n12
bibkey: brouwerjoenoblenoble2024triangularlattice
doi: 10.48550/arXiv.2405.12321
triage: theorem
motivation_gids:
  - D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.result
---

# Four colors for the twelve-row triangular lattice

## Problem

Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble ask in
*Problems on the Triangular Lattice*, §1, Question 1, “What is the minimum
number of colors needed to color the $n$-row triangular lattice such that
no three points constituting the vertices of an equilateral triangle each
receive the same color?” They denote the answer by $f(n)$. This dossier
covers the instance $n=12$. [Versioned Question 1](https://arxiv.org/html/2405.12321v1#Thmquestion1)

### Statement echo

In `D5.S0.FiniteGeometry.TriangularLatticeTwelveColoring`, `Point` consists
of the pairs $(i,j)\in\mathbb N^2$ with $i+j\le 11$. The embedding sends
$(i,j)$ to $(i+j/2,\sqrt{3}\,j/2)$ in `EuclideanSpace ℝ (Fin 2)`. A map
to `Fin k` is `Proper` if each triple of pairwise distinct vertices with
three equal Euclidean distances uses at least two labels. The condition
covers every orientation and side length, and the map may omit labels.

```lean
theorem result : IsLeast {k : ℕ | ∃ color : Point → Fin k, Proper color} 4
```

## Motivation

The nine-row obstruction gives a lower bound of four for every larger
patch by containment. The paper's upper bounds of four at ten and eleven
rows meet that lower bound. Its upper bound rises to five at twelve rows,
giving the first unresolved value in this range of the table.
[Upper-bound table, §2](https://arxiv.org/html/2405.12321v1#S2) · [Nine-row obstruction](brouwer-joe-noble-noble-2024-triangular-lattice-question-2.md)

## Gap

At twelve rows the two bounds give $4\le f(12)\le 5$. The preregistration
records a literature screen covering the source, subsequent work and
repository records. It found no exact twelve-row value in the material
examined. [Preregistration #37548](https://github.com/the-omega-institute/trureturing/issues/37548)

## Route

For signed lattice differences $(x,y)$, the squared Euclidean distance
is $x^2+xy+y^2$. If $(x,y)$ is the displacement from the first vertex to
the second, the equal squared side lengths force the third displacement
to be $(x+y,-x)$ or $(-y,x+y)$. These are the two $60^\circ$ rotations.
The proof derives the alternatives using the dot product and determinant
in lattice coordinates.

The enumeration orders points by $i$ and then by $j$. For each pair of
increasing indices it tests the two possible third vertices, retaining
vertices in the patch with a greater index and equal side lengths. Lean
proves that membership in this list is equivalent to the strict index
ordering and the two Euclidean distance equalities. It checks the
explicit array of 78 labels on the list by kernel reduction. Every
point's array index is $\lfloor i(25-i)/2\rfloor+j$.

For the lower bound, the points with $i+j\le 8$ embed in the twelve-row
patch with the same Euclidean coordinates. Any proper coloring with at
most three labels would restrict to that smaller patch. Injecting the
labels into `Fin 3` would give a proper three-coloring of $T_9$,
contradicting `TriangularLatticeThreeColoring.result`.

## Falsifier

A monochromatic equilateral triple of distinct vertices would falsify
the proposed witness. A proper coloring of $T_{12}$ using at most three
labels would falsify the lower bound. A proof that every assignment of
four labels contains a monochromatic equilateral triple would falsify
the upper bound.

## Evidence

`D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.result` uses
`propext`, `Classical.choice` and `Quot.sound`. The private `certificate`
checks the array on the enumerated triples, `mem_triangles` connects the
enumeration to Euclidean distances, and `lower_bound` uses the nine-row
obstruction. [Lean source](../D5/S0/FiniteGeometry/TriangularLatticeTwelveColoring.lean)

An independent count over all 76,076 unordered triples of the 78 points
found 1,001 equilateral triples and zero monochromatic ones. The check
used $(2x+y)^2+3y^2$, four times the squared Euclidean distance, to
compare the sides.

## Triage

Tier 2 computational frontier. The Lean theorem proves $f(12)=4$, the
exact twelve-row instance of Question 1. The general function $f(n)$
remains outside the theorem's scope.

### What the settlement shows

The combination of the explicit four-coloring and the $T_9$ obstruction
makes four sharp at twelve rows and improves the source's upper bound at
that size. By containment, the same array also supplies an upper bound
of four for the smaller patches. Together with the lower bound from
$T_9$, this gives $f(n)=4$ for $9\le n\le 12$ as a consequence by
restriction. The delivered Lean theorem states the value at $n=12$.

## ASSUMED-UNVERIFIED

The preregistration reports limited forward citation coverage. Literature
completeness and worldwide priority remain unverified.
