---
slug: mehdi-nezhad-2026-finite-lattice-comaximal-domination
bibkey: mehdinezhad2026comaximaldomination
doi: 10.48550/arXiv.2611.08022
url: https://arxiv.org/abs/2611.08022v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.result
---

# Mehdi-Nezhad’s Problem 7.4 on finite lattice comaximal domination

## Problem

> Determine $\gamma(\mathcal{G}(L))$ for finite lattices whose maximal ideals are not all prime.

Section 6 defines an ideal as a nonempty downset closed under finite joins.
The radical $J(L)$ is the intersection of all maximal proper ideals, with
empty intersection $L$. The reduced graph $\mathcal{G}(L)$ has vertex
set $V=L\setminus(\{1\}\cup J(L))$, with an edge between distinct
$x,y\in V$ exactly when $x\vee y=1$. A dominating set contains each
vertex or a neighbor of it. The symbol $\gamma$ denotes the minimum size
of such a set. A maximal ideal $I$ fails to be prime exactly when
there exist $x,y\notin I$ with $x\wedge y\in I$. The question includes
finite lattices with both prime and nonprime maximal ideals.
[Mehdi-Nezhad, arXiv v1, §§6–7, Problem 7.4](https://arxiv.org/pdf/2611.08022v1)

## Motivation

Primeness in Lemma 6.1 realizes all nonempty proper maximal-ideal types.
The diamond $M_3$ in Remark 6.3 shows what can change without that
hypothesis. The ideals below its atoms are nonprime and no element has
a two-ideal type. The reduced graph is a triangle with $\gamma=1$.
A formula based on coatom meets uses the downsets that actually occur.

## Gap

The prime-case theorem uses full type realization. The cited work on
lattice comaximal graphs gives structural invariants, including color
and clique numbers. The literature checked for Problem 7.4 yielded no
uniform domination formula for the requested case. [Preregistration and search scope](https://github.com/the-omega-institute/trureturing/issues/40315)

## Route

Let $C$ be the coatoms and $B(m)=\{x\in V:x\le m\}$. Finiteness
makes every ideal principal and identifies maximal proper ideals with
coatoms, giving $J(L)=\downarrow\bigwedge C$. The empty meet is $1$.
If $V$ is empty then $\gamma=0$, including for the singleton lattice.
Otherwise every coatom is a vertex, and each nonempty $S\subseteq C$
gives a dominating set $S\cup B(\bigwedge S)$ of size
$|S|+|B(\bigwedge S)\setminus S|$.

Choose a minimum dominating set with the largest possible coatom count.
A one-coatom exchange shows that each selected noncoatom has no neighbor
in the set. If there were no selected coatom, a two-coatom exchange
would rule out incomparable coatom types. For nested types, a coatom
above a vertex of smallest type would be undominated. The selected
coatoms therefore form a nonempty seed $S$. The remaining selected
vertices are exactly $B(\bigwedge S)\setminus S$. Every vertex
below the meet shares a proper coatom upper bound with each selected
vertex and must be selected itself. The set difference removes the seed
vertex when $S$ is a singleton. Hence
$$
\gamma(\mathcal{G}(L))=
\min_{\varnothing\ne S\subseteq C}\bigl(|S|+|B(\bigwedge S)\setminus S|\bigr)
\qquad (V\ne\varnothing).
$$

## Falsifier

A nonempty reduced graph with a dominating set smaller than every
coatom-seed union would refute the formula. A mismatch in the ideal
radical, excluded vertices or join adjacency would invalidate its
application to the source graph.

## Evidence

The result is `D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.result`.
Its hypotheses are a lattice, a bounded order and finiteness. In
particular the exact specialization with a maximal ideal $I$ and
$x,y\notin I$ satisfying $x\wedge y\in I$ uses the same reduced
vertex type and the same join adjacency. The graph uses Mathlib order
ideals and the frozen `SimpleGraph.IsDominating` and
`SimpleGraph.dominationNumber` definitions. [Lean source](../D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.lean) · [Source citation](../Library/Algebra/mehdinezhad2026comaximaldomination.md)

The exact applications use Mathlib submodule lattices. The subspaces
of $\mathbb F_2^2$ give the diamond $M_3$ with domination number one
and all three maximal ideals nonprime. In the subspace lattice of
$\mathbb F_2^3$ all seven maximal ideals are nonprime. Each singleton
plane seed costs four because it contains three lines. Two distinct
planes meet in a line and give cost three, and seeds of size at least
three cost at least three. Thus the domination number is three and no
singleton coatom seed attains it. For each plane two distinct lines
outside it meet in zero and witness nonprimeness.

## Triage

### What the settlement shows

The exchange argument proves attainment using only the coatom
incidence structure of the finite lattice. The reduction covers all
finite bounded lattices and therefore includes all finite cases
requested in Problem 7.4. [Frozen result](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/Domination/ComaximalLatticeDomination.lean.json)

Write $R(S)=B(\bigwedge S)\setminus S$ for the vertices left
undominated by the seed. Adding a coatom $d$ outside the seed removes
the residual vertices $x$ with $x\nleq d$. The cost falls precisely
when at least two are removed. More generally, adding a set $A$ of
coatoms removes the union of their individual hits in $R(S)$, so the
cost falls exactly when that union has more than $|A|$ elements.
Consequently, a seed has a strictly better coatom superset exactly
when a single addition improves it. For each residual vertex one can
select an outside coatom that covers it. These selections give a
dominating coatom superset of size at most the seed cost. Hence
minimizing over coatom-only dominating sets gives the same ordinary
domination number when $V$ is nonempty.

A seed with at least two coatoms dominates exactly when its meet
equals the meet of all coatoms. Indeed, such a meet lies strictly
below each seed coatom and belongs to the reduced carrier whenever
it lies outside the radical. A singleton dominates exactly when
no reduced vertex lies strictly below its coatom.

For explicit indexed order and meet tables, search the lattice states
starting at $1$ with transitions that meet with one coatom. Repeated
coatoms can be deleted. A shortest path gives the minimum seed size
for each reached proper state and supplies a minimizing seed when its
downset cost is optimal. The overlap is one at a coatom state and zero
at any other proper state. For $n$ elements and $k$ coatoms, downset and
coatom comparisons take $O(n^2)$ operations and the search takes
$O(nk)$, with table access at unit cost.

Connected component statements here concern the same reduced graph
on $V$. If $V$ is nonempty, every vertex is outside at least one
coatom ideal, so it is adjacent to a coatom. Distinct coatoms are
adjacent to one another. Thus the reduced graph has one connected
component when $V$ is nonempty. The zero-vertex branch has no components.
The paper’s Theorem 6.2(i) identifies the prime case with $T_k[w_L]$
under $2\le k=|\operatorname{Max}(L)|<\infty$. Theorem 3.2’s equality
$\gamma=\gamma_t=\gamma_c=k$ uses $k\ge3$. Proposition 3.3 uses $k=2$
and the two positive type-class sizes $a,b$, giving ordinary and
connected domination number one if a side has size one, and two
otherwise. Connected domination requires the selected set to induce
a connected graph. The two-plane seed union in the binary three-space
contains their common line, which is isolated in the induced subgraph.
The coatom-seed formula computes ordinary
domination, and these prime-case results retain their stated
hypotheses. Problem 7.2 on weighted independent domination and the
infinite-maximal-ideal branch of Theorem 6.2(ii) lie outside the
finite-lattice formula. [Source §§3, 6–7](https://arxiv.org/pdf/2611.08022v1)

## ASSUMED-UNVERIFIED

Completeness beyond the literature surveyed in the preregistration
remains unverified. The table evaluator has an operation count for
unit-cost table access and no verified executable implementation.
