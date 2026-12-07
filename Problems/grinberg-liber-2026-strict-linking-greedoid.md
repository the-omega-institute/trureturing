---
slug: grinberg-liber-2026-strict-linking-greedoid
bibkey: grinbergliber2026phylogenetic
doi: 10.48550/arXiv.2612.02365
url: https://arxiv.org/abs/2612.02365v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation.result
---

# Grinberg and Liber’s Question 6.1 on strict linking greedoids

## Problem

Grinberg and Liber ask whether the family of cardinality-wise maximizers of a concave phylogenetic function is a linking greedoid in the sense of Korte, Lovász and Schrader, §IV.2.15. Under that definition the directed graph has the given ground set as its full vertex set. A set of size $k$ is feasible when the terminal list has at least $k$ entries and the set can be linked bijectively to the first $k$ distinct terminals by pairwise vertex-disjoint simple directed paths. A zero-edge path occupies its one vertex. [Question 6.1](https://arxiv.org/html/2612.02365v1#S6.Thmtheorem1) · [Textbook chapter](https://doi.org/10.1007/978-3-642-58191-5_4)

## Motivation

Example 1.2 supplies four leaves in the two groups $\{a,b\}$ and $\{c,d\}$. The objective counts the groups met by the selected set. Every triple maximizes, while a pair maximizes exactly when it meets both groups. These conditions jointly constrain any ordered terminal list and its linkages. [Example 1.2](https://arxiv.org/html/2612.02365v1#S1.Thmtheorem2)

## Gap

The source poses the strict representation question for the whole class. The preregistered verification in issue #40780 records the four-leaf witness, the informal argument already known at registration, and the bounded literature screen. That screen found no strict settlement within its scope. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/40780#issuecomment-7456855992)

## Route

The rooted tree has internal vertices $r,u,v$ and edges $ru,rv,ua,ub,vc,vd$. The contributions on $ru$ and $rv$ are $j\mapsto\min(j,1)$ for the selected descendant count $j$. The other four contributions are zero. The formal claim asks for a relation on exactly the four leaves and a distinct terminal list that realizes the maximizing sets at every size.

The full set is feasible, so the terminal list contains all four vertices. The first two terminals link to themselves and must lie in different groups. Write $z$ for the fourth terminal, $x$ for the first or second terminal in its group, $y$ for the other one, and $t$ for the third terminal. The maximizing triple $\{x,t,z\}$ must link to $\{x,y,t\}$. The path ending at $y$ cannot use $x$ or $t$ because other paths end there. Its start is $z$ and its only available vertices are $z$ and $y$, forcing the arc $z\to y$. Together with the singleton path at $x$, this arc links the submaximal same-group pair $\{x,z\}$ to the first two terminals.

## Falsifier

A strict representation of all size layers of Example 1.2 would falsify the local obstruction. In particular it would have to realize all triples and reject both same-group pairs. The forced arc gives a direct contradiction between those requirements.

## Evidence

The closed Lean proposition `claim` quantifies over every directed edge relation on the four leaves and every distinct terminal list. The compiled `result` has type `¬ claim`. Its proof uses the endpoint-bijection bridge and the four-vertex obstruction. [Lean module](../D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation.lean) · [Blueprint](../Blueprint/D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation.md)

## Triage

### What the settlement shows

The strict universal claim is refuted by the four-element example. Its feasible triples force a linkage for a same-group pair. The frozen declaration is `D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation.result`.

The auxiliary-vertex formulation admits a representation via the positive complete flag of Grinberg and Liber’s Theorem 1.1 and Boretsky’s Theorem 1.1, Definition 4.22 and Theorem 4.25. In the network for the cell containing that flag, nonzero minors correspond to disjoint paths from the prescribed prefix of primed sources to the selected ground elements. Reversing the arcs gives the required direction and the empty set uses the empty family. This is a literature consequence. It leaves the source’s positive flag theorem intact. [Grinberg and Liber’s Theorem 1.1](https://arxiv.org/html/2612.02365v1#S1.Thmtheorem1) · [Boretsky](https://doi.org/10.5802/alco.511) · [Citation note](../Library/LinearAlgebra/grinbergliber2026phylogenetic.md)

## ASSUMED-UNVERIFIED

The public excerpts of *Greedoids* at pp. 53 and 137 support the full-vertex convention and the ordered node-disjoint linkages. Access to the complete typeset pages and exhaustive citation-forward coverage remain unverified. [Public excerpts](https://books.google.com.sg/books?id=IeDrCAAAQBAJ&pg=PA53&dq=%22linking+greedoid%22+%22node-disjoint%22) · [Fink and Olarte, Definition 7.2 and Proposition 7.3](https://arxiv.org/pdf/1903.08288v3#page=40)
