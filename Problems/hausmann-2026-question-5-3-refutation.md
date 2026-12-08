---
slug: hausmann-2026-question-5-3-refutation
bibkey: hausmann2026weightedmaxcut
doi: null
url: https://arxiv.org/html/2611.05178v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion54Refutation
---

# A pentagon obstruction to Hausmann Question 5.3

## Problem

Will Hausmann, *Weighted Max Cut in Subcubic Graphs*, arXiv:2611.05178v1,
asks the following in §5, Question 5.3. [Source, p. 13](https://arxiv.org/pdf/2611.05178v1#page=13)

> Does every triangle-free subcubic graph \(G\) admit a partition
> \(V(G)=L\cup R\) such that \(L\) is independent and, for every component
> \(C\) of \(G[R]\) and every vertex \(v\in L\), the graph
> \(G[V(C)\cup\{v\}]\) is bipartite?

The input is a finite simple undirected graph of maximum degree at most
three with no triangle. The parts are disjoint and exhaustive. Every component
of the actual induced graph \(G[R]\), including singleton components,
is tested against each \(v\in L\).

The ordinary set-partition reading requires both parts to be nonempty.
The reading with an explicit requirement that \(G[R]\) be bipartite allows
empty parts and retains the local test. One graph, \(GP(7,2)\), refutes
both readings. If empty parts are allowed and only the displayed local
test is imposed, \(L=\varnothing\), \(R=V(G)\) gives a vacuous solution
for every graph.

## Motivation

Theorem 2.2 gives a weighted cut bound for cubic graphs with a partition
whose residual components are bipartite, whose other side consists of edges
and isolated vertices, and whose unions of one component from each side are
bipartite. When \(L\) is independent its components are singletons,
so the last condition specializes to the local test in Question 5.3.
For nonempty \(L\), a local coloring for a fixed \(v\in L\) restricts
to a coloring on each residual component, and these combine to color
\(G[R]\). Explicit residual bipartiteness supplies this premise also
when \(L\) is empty. The source identifies Question 5.3 as a sufficient
structural route to Conjecture 1.2, the weighted four-fifths bound for
triangle-free subcubic graphs. [Source, §§1, 2, and 5](https://arxiv.org/html/2611.05178v1)

## Gap

Theorem 2.2 takes the partition structure as a hypothesis. Lemma 4.7
supplies an independent side with residual component order at most six,
which permits a residual five-cycle as far as the size bound is concerned.
The Question 5.4 refutation gives the labelled graph and its legality.
Its connected-four-vertex obstruction is about component order. The
Question 5.3 obstruction uses odd cycles that survive inside a residual
component or reappear when a single vertex is adjoined.
[Source, §§2 and 4.3](https://arxiv.org/html/2611.05178v1) · [Question 5.4 dossier](hausmann-2026-question-5-4-refutation.md)

## Route

Label the outer and inner vertices by \(u_i=i\) and \(v_i=7+i\), with
indices modulo seven. The edges are \(u_iu_{i+1}\), \(u_iv_i\), and
\(v_iv_{i+2}\). The graph has degree three at every vertex. The legality
lemma for Question 5.4 gives the needed degree bound and odd girth five,
which excludes triangles. [Graph and legality](../D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion54Refutation.lean)

Use the seven pentagons
\[
u_i,\ u_{i+1},\ u_{i+2},\ v_{i+2},\ v_i
\qquad (i\in\mathbb Z/7\mathbb Z).
\]
Successive positions are adjacent, including the last and first. If exactly
one vertex belongs to \(L\), the other four form a path in \(G[R]\).
Adjoining the omitted vertex to that path's component restores an odd
cycle. If a pentagon misses \(L\), it lies in one residual component.
It survives adjoining any vertex of a nonempty \(L\), and it also
directly violates residual bipartiteness when the latter is required.

Independence permits at most two vertices of \(L\) on each pentagon.
Thus the seven rows must each have exactly two. If \(a\) and \(b\)
count the selected vertices in the outer and inner layers, respectively,
each outer vertex occurs in three rows and each inner vertex in two.
This gives \(3a+2b=14\). The two layers are seven-cycles, so independence
gives \(a,b\le 3\). Parity makes \(a\) even, hence \(a\le 2\), forcing
\(3a+2b\le 12\).

## Falsifier

Take \(G=GP(7,2)\). A disjoint exhaustive pair with \(L\) independent,
the local coloring property, and either scope condition would satisfy the
impossible incidence count above. The same input rules out a claim that
allows a different choice of scope condition for each graph.

## Evidence

The Lean module defines \(\mathsf{claim}:\mathrm{Prop}\) with universal
quantifiers over finite decidable vertex presentations and simple graphs
with decidable adjacency. Its hypotheses are \(\deg_G(v)\le 3\) for every
vertex and the absence of a three-clique. Classical decidability instances
suffice for arbitrary finite simple graphs. The conclusion has the form
\[
\exists L,R\subseteq V,\quad
  L\cap R=\varnothing\ \land\ L\cup R=V\ \land\ L\text{ independent}
  \ \land\ \big((L\ne\varnothing\land R\ne\varnothing)
                      \lor G[R]\text{ is 2-colorable}\big)
  \ \land\ \forall C\in\operatorname{Comp}(G[R])\ \forall v\in L,\
                      G[V(C)\cup\{v\}]\text{ is 2-colorable}.
\]
The component vertex set is the image of the component support under the
subtype inclusion into \(V\). Each scoped assertion would imply this
disjunctive claim. The theorem \(\mathsf{result}:\neg\mathsf{claim}\)
uses the same counterexample for both branches.

The proof uses the Question 5.4 graph, its decidable adjacency, and its
legality theorem. Mathlib's three-clique/three-cycle equivalence supplies
the triangle-free clause, and adjacency within \(G[R]\) propagates
membership in one component. Lean checks the concrete cycle edges and
distinct positions by kernel reduction. The incidence identity and the
contradiction are deductive. [Lean source](../D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.md)

## Triage

The registered target covers the two nonvacuous readings of Question 5.3.
[Issue 41888](https://github.com/the-omega-institute/trureturing/issues/41888)

### What the settlement shows

- **Proved.** The obstruction comes from the seven pentagons jointly
  requiring fourteen incidences with \(L\). The two layers cannot supply
  that many with the parity and independence constraints.
  GID `D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.result`.
- **Direct consequence.** The literal local condition with empty parts
  allowed holds with \(L=\varnothing\) in every graph. On a bipartite graph
  with an edge, its two color classes also give a partition with both
  parts nonempty and the local property. These are scope consequences
  of the partition definitions.
- **Literature.** Theorem 2.2 still gives its conditional weighted bound.
  Lemma 4.7 gives the residual-order-six statement. The negative result
  concerns the proposed universal structural premise. It leaves the
  weighted four-fifths conjecture on the broader triangle-free subcubic
  class and the distinct Question 5.5 unresolved here.
  [Source, §§1, 2, 4.3, and 5](https://arxiv.org/html/2611.05178v1)

## ASSUMED-UNVERIFIED

Global literature coverage, novelty, and priority remain
ASSUMED-UNVERIFIED. The bounded source and project comparison identified
a different refutation for Question 5.4, and the preregistration records
a rate-limited citation-index query. Minimality of \(GP(7,2)\) and a
classification of other obstructions remain open here.
[Existing paper citation](../Library/Certificates/hausmann2026weightedmaxcut.md) · [Issue 41888](https://github.com/the-omega-institute/trureturing/issues/41888)
