---
slug: phunphayap-noppakaew-pongsriiam-2023-arithmetic-polygons
bibkey: phunphayap2023digitsumarcs
doi: 10.61091/um124-06
url: https://arxiv.org/abs/2303.13017v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.result
---

# Question 9 on arithmetic graph polygons

## Problem

Phakhinkon Napp Phunphayap, Passawan Noppakaew and Prapanpong Pongsriiam,
*Directed graphs of integers with arcs determined by an arithmetic function*,
arXiv:2303.13017v1, §3, Question 9, p. 11, ask

> A triangle in a directed graph G = (V, E) is a triple (v₁, v₂, v₃) such that there exist directed edges from v₁ to v₂, v₂ to v₃, and v₃ to v₁. If n ≥ 3, an n-polygon in G is an n-tuple (v₁, v₂, …, vₙ) such that there are directed edges connecting from vₙ to v₁ and from vᵢ to vᵢ₊₁ for each i = 1, 2, …, n − 1. Suppose g is an arithmetic function, V = ℕ, and there exists a directed edge from n to u if there exists a g-arc from n to u. Are there infinitely many triangles or n-polygons in G?

The introduction (p. 2) states that a g-arc between positive integers x and y
exists if a positive integer m is divisible by x and g(m) = y. It restricts
the arithmetic functions to those that are surjective or have range a
cofinite subset of ℕ ∪ {0}. Here the paper's ℕ is the set of positive
integers.

The general affirmative reading for every admissible g and every fixed length
n ≥ 3 is the claim registered in [#45269](https://github.com/the-omega-institute/trureturing/issues/45269).
The exact source is [arXiv v1, pp. 2 and 11](https://arxiv.org/pdf/2303.13017v1).
The [shared Library note](../Library/Digit/phunphayap2023digitsumarcs.md)
also supplies the source definition of the arc relation.

### Statement echo

| Source clause | Lean counterpart | Fidelity |
| --- | --- | --- |
| Arithmetic function on positive integers with values in ℕ ∪ {0} | `g : ℕ+ → ℕ` | Every positive input is permitted and zero is a possible output. |
| Surjective or cofinite range in ℕ ∪ {0} | `Function.Surjective g ∨ (Set.range g)ᶜ.Finite` | Full disjunction, with complement in the nonnegative codomain. |
| V = ℕ of the source | `Digraph ℕ+` | All vertices are positive. |
| A g-arc x to y has a positive witness m with x dividing m and g(m) = y | `arithmeticGraph g` | Exact positive witness, positive-natural divisibility and natural value equality. `arc_iff` identifies natural divisibility. |
| Ordered n-tuple (v₁,…,vₙ) | `v : Fin n → ℕ+` | All ordered tuples are included, with repetition permitted. |
| Consecutive edges and the edge vₙ to v₁ | `ClosedTuple` via `cyclicNext` | Zero-based indices use remainder modulo n, including the last-to-first edge. |
| Infinitely many n-polygons at each fixed n ≥ 3 | `∀ n : ℕ, 3 ≤ n → (polygons g n).Infinite` | Infinitude of the actual set of ordered tuples, including triangles at n = 3. |
| Negative general answer | `result : ¬ claim` | Closed negation of the full affirmative proposition. The witness gives emptiness at every covered length. |

## Motivation

Cofiniteness of an arithmetic function's range alone gives insufficient
control of the direction of its g-arcs. The successor function has all
outputs at least two, yet the natural vertex label increases along every
edge. This rules out all nonempty closed directed tuples in its graph.

## Gap

The preregistration [#45269](https://github.com/the-omega-institute/trureturing/issues/45269)
reports a search by arXiv identifier, author and title that found the
repository's earlier Question 3 settlement under #19415. It also reports no
entries from the arXiv title/keyword search for g-arcs and polygons. The
original paper lists Question 9 among its possible research problems. The
recorded search scope supports the external named question route.
Global literature completeness is ASSUMED-UNVERIFIED.

## Route

Take the function $g(m)=m+1$. The private theorem
`successor_range_complement` proves
$(\operatorname{range} g)^c=\{0,1\}$ in the nonnegative naturals.
`successor_cofinite_range` derives finiteness of the complement.
`arc_iff` permits ordinary natural divisibility, and `successor_arc_increases`
uses `Nat.le_of_dvd` and positivity of the witness to prove $x<y$ on each arc.

For any nonempty closed tuple, select an index maximizing the vertex rank
with `Finset.exists_max_image`. Its cyclic successor is also an index in
the tuple, which contradicts the assumed strict increase. This is
`not_closedTuple_of_increasing`, used by `successor_polygons_empty`.
The private `cofinite_counterexample` packages the same witness and the
empty set at every length n ≥ 3. The public `result` specializes
`claim` to that witness and length three. Finiteness of the empty set
contradicts the infinitude required by `claim`.

The independent statement check uses a source tuple indexed by
`Fin (k+1)`, with the consecutive-edge witnesses for each i in `Fin k`
and a separate last-to-first witness. The bridge uses the identity of
`cyclicNext i.castSucc` with `i.succ`, and of
`cyclicNext (Fin.last k)` with zero. This represents every length n ≥ 3
as k+1 and provides a biconditional between the two affirmative statements.

## Falsifier

An element of the successor graph's polygon set at some length n ≥ 3,
a non-increasing successor arc with positive divisibility witness,
or an infinite complement of the successor range would defeat the witness.
The primary proof addresses these conditions for the unbounded domains.

## Evidence

The settling module is `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.lean`.
The source provenance is the shared citation `phunphayap2023digitsumarcs`.
The sole public theorem is `result`. The private proof helpers are
consumed in its proof path. The canonical Scribe presents the five public
definitions and the expanded negation. The theorem `result : ¬ claim` is
frozen, and the final Scribe carries the matching `Refuted` marker.

The exact statement expands the range alternatives and each directed edge
witness, including the closing edge. The Lean proof and exact statement
check were verified with axiom closure
`[propext, Classical.choice, Quot.sound]` before the module received its
`ArithmeticMaps` address.

Escape registration disposition under CLAUDE.md §3.9. The designated
`result` of `basis=refutes` is exempt. The five other public declarations
are definitions. No Reg mirror is required for this retained public
declaration set.

## Triage

Tier 1 external named question under #45269.
`admission_basis: open-problem-resolution (#45269; Refuted)`.
`generality: I` with certified-instance refutation utility.
The proof uses positive-natural divisibility, finite maxima and elementary
logic. The proof-shape assessment is bind-only and relies on the named
open-problem settlement for admission.

| Result | Status and evidence |
| --- | --- |
| Exact negative answer under the full range disjunction | Proved in the canonical `result`. |
| A single cofinite-range function has no polygon at any n ≥ 3 | Proved in `cofinite_counterexample`. |
| Strictly increasing rank excludes every nonempty closed tuple | Proved in `not_closedTuple_of_increasing`. |
| Wrap-around and natural divisibility encode the source | Verified by the compiled biconditional with the independent whole-claim formulation. |
| Surjective-only variant with exactly one tuple at every length | Outside this result's scope. |
| Polygon infinitude for s_b, τ, ω and Ω individually | Outside the general refutation's scope. |

The witness locates the failure in the absence of any condition controlling
whether edges can return to smaller vertices. A strictly increasing rank
is already enough to exclude every closed tuple of positive length. The
paper proposes Question 9 in its final section as a future question. Its
preceding theorems about specified arithmetic functions are independent of
this universal affirmative reading. The paper makes no distinct-vertex
requirement for Question 9, and the empty set also excludes tuples with
distinct vertices.

## ASSUMED-UNVERIFIED

Global prior-art completeness and priority remain ASSUMED-UNVERIFIED.
The pinned arXiv text and the public preregistration are the source
authorities used for the statement.
