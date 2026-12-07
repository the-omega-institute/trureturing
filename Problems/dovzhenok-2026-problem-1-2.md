---
slug: dovzhenok-2026-problem-1-2
bibkey: dovzhenok2026totallycolored
doi: 10.48550/arXiv.2612.05704
url: https://arxiv.org/abs/2612.05704v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.result
---

# Dovzhenok Problem 1(2) on totally colored disconnected patterns

## Problem

Tatiana Dovzhenok's *Totally colored $(F,\phi)$-irregular graphs*, arXiv:2612.05704v1, §4, p. 8, Problem 1, asks for a characterization of the totally colored finite patterns of order at least three that admit infinitely many pairwise non-isomorphic irregular hosts of the same type. Item (2) asks if this holds whenever “$F$ is a disconnected undirected graph with $|E(F)|\ge 2$”. The definitions of graph, subgraph, total coloring, color isomorphism, and irregularity are in §1, p. 2, in the paragraphs from “Throughout this paper” through the displayed degree inequality. [Problem 1](https://arxiv.org/pdf/2612.05704v1#page=8) · [Definitions](https://arxiv.org/pdf/2612.05704v1#page=2)

### Statement echo

For every nonempty palette $\mathcal C$ and every fixed totally $\mathcal C$-colored finite simple undirected pattern $(F,\phi)$ with $|V(F)|\ge 3$, $F$ disconnected, and $|E(F)|\ge 2$, the proposed condition asserts the existence of a sequence $(G_i,\chi_i)_{i\in\mathbb N}$ of finite totally $\mathcal C$-colored simple undirected hosts. For every $i$, the counts
$$
d_i(v)=\bigl|\{S\subseteq G_i : v\in V(S),\ (S,\chi_i|_S)\cong_{\mathrm{col}}(F,\phi)\}\bigr|
$$
are pairwise distinct as $v$ ranges over $V(G_i)$. For all distinct $i,j$, the hosts must be non-isomorphic. The formal claim allows pairwise distinct color-isomorphism types. An infinite family of pairwise distinct ordinary graph-isomorphism types would also satisfy that condition.

Here $S$ ranges over actual subgraphs, with any allowed edge subset on their selected vertices. Each qualifying subgraph contributes one count. Color isomorphism preserves vertex and edge colors, and the colors on $S$ are inherited from the host. The total colorings are arbitrary. In Lean the edge color is represented by a function on unordered vertex pairs whose restriction to graph edges is used. The common palette is explicit, and labeling any finite host with $\operatorname{Fin}(n)$ for its order $n$ preserves copies, degrees, and color isomorphism.

## Motivation

Two components with distinct vertex colors can make the pattern degree on one color class a fixed multiple of the ordinary degree in a simple graph. The resulting obstruction applies uniformly to finite hosts with arbitrarily many vertices and arbitrary extra edges.

## Gap

The full characterization from Problem 1 and its sufficient conditions in items (1) and (3) remain open here. The refutation leaves open which other disconnected patterns admit infinite irregular families.

## Route

Use the palette $\{\mathrm{red},\mathrm{blue}\}$ and the pattern $F=2K_2$. Give the vertices of one edge color red and the vertices of the other edge color blue. Color both edges red. In a host let $R$ and $B$ be the respective red and blue vertex classes, and let $H_R$ and $H_B$ have precisely the red host edges internal to their respective classes.

Each qualifying subgraph is the union of one edge of $H_R$ and one edge of $H_B$, and vice versa. The vertex colors distinguish the two edges of the union, so this correspondence is bijective even if several isomorphisms realize the same subgraph. Extra host edges can be omitted. Restricting the bijection to copies containing $v\in R$ gives
$$
d(v)=\deg_{H_R}(v)\,|E(H_B)|.
$$
If there is a copy, then $|R|\ge 2$. If the simple degrees of $H_R$ were distinct, they would exhaust $0,\ldots,|R|-1$, forcing both an isolated and a universal vertex. These two vertices cannot coexist. Hence two red vertices have equal simple degrees and equal copy counts. If there is no copy, all copy counts are zero. Every irregular host has order at most one. Over the fixed two-color palette the empty graph and the two singleton colors give only three color-isomorphism types.

## Falsifier

A finite host of order at least two with injective pattern degree for this exact two-color matching under the inherited subgraph convention would invalidate the uniform obstruction. The counterexample meets all three eligibility conditions in item (2).

## Evidence

The closed Lean definition `claim` states the universal existence condition. The theorem `D5/S3/Combinatorics/Graph/Coloring/DovzhenokDisconnectedRefutation.result` has literal type `Not claim`. Its proof uses the copy bijection, repeated simple degrees, and the finite set of host types. The compiled utility evidence designates this result as the refutation of `claim`. It is the module's sole source-authored public theorem and qualifies for the refutation-result registration exemption in §3.9. [Preregistration #39677](https://github.com/the-omega-institute/trureturing/issues/39677) · [Registration evidence](https://github.com/the-omega-institute/trureturing/issues/39677#issuecomment-7407530026)

## Triage

- **Refuted.** The universal sufficient condition in §4, Problem 1(2), with the nonempty common palette and the actual-subgraph convention of §1. The same witness refutes the condition under the strict palette variant mentioned immediately after Problem 1 because the pattern uses both colors in the palette.
- **Proved for this pattern.** A copy forces repeated degree on the red vertex class, and the absence of copies gives constant zero degree. The obstruction excludes every host of order at least two.
- **Open here.** The full classification, the connected undirected condition in item (1), and the weakly connected oriented condition in item (3). Induced and rooted variants are separate questions.
- **Literature.** The related work checked in the preregistration treats uncolored copies. The pin is arXiv:2612.05704v1. [Preregistration #39677](https://github.com/the-omega-institute/trureturing/issues/39677)

## ASSUMED-UNVERIFIED

Exhaustive literature completeness and publication priority remain unverified.
