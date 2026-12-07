---
slug: brouwer-joe-noble-noble-2024-triangular-lattice-question-2
bibkey: brouwerjoenoblenoble2024triangularlattice
doi: 10.48550/arXiv.2405.12321
url: https://arxiv.org/html/2405.12321v1#Thmquestion2
triage: theorem
motivation_gids:
  - D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.result
---

# No proper three-coloring of the nine-row triangular lattice

## Problem

Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble ask in
*Problems on the Triangular Lattice*, §2, Question 2, “Is it true that
$T_9$ has no proper $3$-coloring?” A proper coloring forbids a monochromatic
equilateral triangle of any orientation or side length within the patch.
[Versioned Question 2](https://arxiv.org/html/2405.12321v1#Thmquestion2)

### Statement echo

In `D5.S0.FiniteGeometry.TriangularLatticeThreeColoring`, `Point` is
`{p : ℕ × ℕ // p.1 + p.2 ≤ 8}`, and `embed` sends $(i,j)$ to
$(i+j/2,\sqrt{3}\,j/2)$ in `EuclideanSpace ℝ (Fin 2)`. This is the
nine-row patch in unit lattice coordinates. The function to `Fin 3`
may use any subset of the three labels.

```lean
theorem result (color : Point → Fin 3) :
    ∃ p q r : Point,
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      color p = color q ∧ color p = color r ∧
      dist (embed p) (embed q) = dist (embed p) (embed r) ∧
      dist (embed p) (embed q) = dist (embed q) (embed r)
```

## Motivation

The least number of colors for $T_9$ depends on the first case beyond the
paper's three-color examples. The obstruction must hold for the full
equilateral-triple hypergraph, as triangles can span several rows and have
edges in directions other than the three lattice axes.

## Gap

The source supplies a proper three-coloring of $T_8$ and the upper bound
$f(9)\leq4$. It reports a Sage search that found no three-coloring of
$T_9$ and leaves the lower bound as Question 2. The literature screen
recorded in the preregistration found no certified settlement in the
works and records it examined. One citing record could not be retrieved
from OpenAlex. [Source, §2](https://arxiv.org/html/2405.12321v1#S2) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/37397)

## Route

For signed coordinate differences $a=i-i'$ and $b=j-j'$, the square of
the Euclidean distance is $a^2+ab+b^2$. The Lean proof establishes this
identity and the equivalence between equality of distances and equality of
their integer squared lengths. The row-order list covers the patch, has
length 45, and has no repeated points. Each triple of increasing indices
is selected exactly when its three squared distances agree.

The formula has 135 variables and 1,037 clauses. Each point gets an
at-least-one-color clause, and each of the 330 equilateral triples gets
one forbidden-monochromatic clause per color. Two unit clauses fix the
color at $(3,2)$ to zero and exclude color two at $(4,2)$. A global
permutation first sends the first point's color to zero. If the second
point then uses color two, swapping one and two fixes the first point
and sends the second to one. This works whether the two points started
with the same color or different colors. A putative proper coloring
induces a valuation by marking its chosen color at each point, so
at-most-one-color clauses are unnecessary for the implication.

CaDiCaL from the pinned Lean toolchain supplies an LRAT trace during
elaboration. Mathlib constructs the proof term for that trace, and Lean
checks that it derives the empty clause for the generated formula. The
repository's `LRATUnsatisfiable.Refutation.sound` applies this result
to the valuation from the coloring.

## Falsifier

A function assigning one of three labels to each of the 45 points and
avoiding all 330 equilateral triples would falsify the statement.
The correspondence uses signed differences, strictly increasing
indices and the ordinary Euclidean distance, so reversed differences,
degenerate triples and rotated triangles are handled by the respective
distance and distinctness conditions.

## Evidence

The Lean source is
`D5/S0/FiniteGeometry/TriangularLatticeThreeColoring.lean`. The theorem
uses `propext`, `Classical.choice` and `Quot.sound`. Its checker instance is
the LRAT empty-clause proof for the concrete formula, and the
terminal result applies it to the full published question.

Independent enumeration used all unordered three-element subsets of the
45 points. For each pair it evaluated $(2a+b)^2+3b^2$, four times the
squared Euclidean distance. Exactly 330 of the 14,190 subsets gave
three equal values. The count is independent finite arithmetic evidence.

## Triage

Tier 2 computational frontier. Question 2 is **proved** in Lean.
Together with the literature-attested four-color upper bound, it gives
$f(9)=4$. The upper bound is supplied by the source rather than by a
Lean four-coloring construction in this dossier. [Upper-bound table](https://arxiv.org/html/2405.12321v1#S2)

Every larger triangular patch contains $T_9$, so the same obstruction
implies the prose lower bound $f(n)\geq4$ for all $n\geq9$. Other exact
values are outside this theorem.

## ASSUMED-UNVERIFIED

Literature completeness and worldwide priority remain unverified. The
four-color upper bound is cited from the paper.
