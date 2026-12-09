---
slug: hellmuth-2023-problem-3-convex-subgraph-medico
bibkey: hellmuthmedico2023
doi: 10.48550/arXiv.2304.06453
url: https://arxiv.org/abs/2304.06453v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico
---

# Medico vertices in nonempty convex subgraphs

## Problem

Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu pose Problem 3 in §5.1, printed p. 12 of arXiv:2304.06453v1. The journal DOI is 10.26493/1855-3974.3134.87b. [Problem 3](https://arxiv.org/pdf/2304.06453v1#page=12) · [Journal article](https://doi.org/10.26493/1855-3974.3134.87b) · [Source note](../Library/Convexity/hellmuthmedico2023.md)

> Is every convex subgraph of a k-median graph G a 1-median graph?

Yes for nonempty convex subgraphs. If a connected simple graph $G$ has a medico vertex, every geodesically convex subgraph $H$ with at least one vertex is connected and has a medico vertex in its own graph metric. This covers the source's finite $k$-median graphs for $k\ge 1$, and the theorem allows arbitrary vertex types.

## Motivation

In the archived source, the interval $I_G(a,b)$ is the set of vertices on shortest $a$-to-$b$ paths in $G$, equivalently those $z$ satisfying $d_G(a,z)+d_G(z,b)=d_G(a,b)$. A median of $a,x,y$ is a vertex in $I_G(a,x)\cap I_G(a,y)\cap I_G(x,y)$. Under Definition 3.1, $a$ is a medico if this intersection is a singleton for every pair $x,y$ for which $a,x,y$ are pairwise distinct. A $k$-median graph has $k$ distinct vertices with this property, so the 1-median condition asks for a medico vertex. Convexity requires every shortest ambient path between vertices of $H$ to lie in $H$, including its edges. On one or two vertices the distinct-triple condition is vacuous. Nonemptiness supplies a vertex that can satisfy it. [Archived source](https://arxiv.org/pdf/2304.06453v1)

## Gap

Proposition 5.19, printed p. 14, gives the convex-subgraph result under a modularity hypothesis. Its proof begins by taking a vertex of the convex subgraph, using the ambient medico when it belongs to the subgraph and choosing a closest vertex otherwise. If the empty graph is permitted as a subgraph, it satisfies the literal shortest-path condition vacuously and has no medico vertex. [Proposition 5.19](https://arxiv.org/pdf/2304.06453v1#page=14) · [Proof, printed p. 15](https://arxiv.org/pdf/2304.06453v1#page=15)

For nonempty convex subgraphs, it suffices to use the ambient median property on triples containing a single ambient medico. The closest-point argument supplies a medico even when the ambient one lies outside the subgraph.

## Route

An ambient walk whose length equals the distance between its endpoints is a shortest path, since removing a repeated-vertex segment would shorten it. Convexity therefore places all vertices and edges of each such walk in $H$. Lifting an ambient shortest walk yields an actual walk of equal length in $H$, proving connectivity and $d_H\le d_G$ on its vertices. Mapping a shortest walk in $H$ back to $G$ proves $d_G\le d_H$. Also, if $z\in I_G(x,y)$ with $x,y\in V(H)$, concatenate shortest walks from $x$ to $z$ and from $z$ to $y$. Their total length is $d_G(x,y)$, so convexity puts $z$ in $H$.

Choose $v\in V(H)$ minimizing $d_G(\mu,v)$, where $\mu$ is an ambient medico. The attained distances form a nonempty subset of the natural numbers and hence have a least member. If $\mu$ belongs to $H$, the minimum is zero and $v=\mu$. For $x\in V(H)$ with $\mu,v,x$ pairwise distinct, their unique ambient median $z$ belongs to $I_G(v,x)$, so $z\in V(H)$. Membership in $I_G(\mu,v)$ gives $d_G(\mu,z)+d_G(z,v)=d_G(\mu,v)$. Minimality forces $d_G(z,v)=0$, hence $z=v$. It follows that $v\in I_G(\mu,x)$ for every $x\in V(H)$, including the coincident cases.

Now take $v,x,y$ pairwise distinct in $H$. Then $\mu,x,y$ are also pairwise distinct, and their unique ambient median lies in $H$ by closure of $I_G(x,y)$. For any candidate $z\in V(H)$, substitute $d_G(\mu,t)=d_G(\mu,v)+d_G(v,t)$ for $t=x,y,z$. Cancelling $d_G(\mu,v)$ makes the two interval conditions involving $\mu$ equivalent to those involving $v$, while the condition on $I_G(x,y)$ is common to both triples. This transfers existence and uniqueness to the triple $v,x,y$. Equality of the distances then gives the same unique median using shortest paths in $H$.

## Falsifier

A connected graph with an ambient medico and a nonempty convex subgraph in which every vertex has a pairwise distinct triple with zero or multiple medians in the subgraph metric would refute the conclusion. A shortest ambient path between subgraph vertices that uses an omitted edge would refute convexity of the proposed witness.

## Evidence

The settling declaration is `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico`. Its premises are ambient connectedness, an ambient `Medico G μ`, `GeodesicallyConvex H` and `H.verts.Nonempty`. It concludes `H.coe.Connected ∧ ∃ v : H.verts, Medico H.coe v`, where `H.coe` uses the edges of the given subgraph. Its axiom closure is `Classical.choice`, `Quot.sound` and `propext`. [Lean endpoint](../D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.lean)

The Reg registration has status `declared_validated` with a `source-equivalence` bridge. Its readout is $K\mapsto\mathrm{Medico}\,K$ on graphs $K$ over the subgraph's vertex subtype, evaluated at `H.coe` in the endpoint law. The registration proves the actual law, checks failure after replacing the readout by the constantly false predicate, and witnesses readout dependence by comparing a star and an edgeless graph on the same three vertices. [Endpoint Reg](../Reg/D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.lean)

## Triage

The theorem settles Problem 3 for nonempty convex subgraphs. [Issue #41934](https://github.com/the-omega-institute/trureturing/issues/41934)

## ASSUMED-UNVERIFIED

The literature check covered the archived arXiv version, its journal publication and arXiv:2612.06800v1. The follow-up addresses original Problem 1 and questions about regular graphs. The checked sources yielded no separate resolution of Problem 3 beyond the modular special case in the original paper. Literature priority outside those references remains unverified. [Archived source](https://arxiv.org/pdf/2304.06453v1#page=12) · [Journal DOI](https://doi.org/10.26493/1855-3974.3134.87b) · [Follow-up](https://arxiv.org/abs/2612.06800v1)
