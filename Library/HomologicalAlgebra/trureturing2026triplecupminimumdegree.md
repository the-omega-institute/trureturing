---
bibkey: trureturing2026triplecupminimumdegree
authors: Trureturing contributors
year: 2026
title: Minimum degree twelve in fourteen-label triple supports
doi: null
url: https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7625404806
claim: Every vertex of a fourteen-vertex rational triple-detecting support has graph degree at least twelve.
strata_touched: []
license: citation-only
triage: anchor
---

# Minimum degree twelve in fourteen-label triple supports

Let a rational simplicial 3-cycle on fourteen vertices detect a product of three degree-one classes. Every vertex of its pure support has degree at least twelve. Its graph is therefore $K_{14}$ with a matching removed. The bound applies to arbitrary finite simplicial complexes carrying the detecting cycle.

The graph-preserving reduction makes every supported edge link have girth at least five. The six- and seven-label restriction bounds limit the graph of a vertex link to eight edges on any five labels and twelve on any six. The radius-two girth count bounds triangle incidence by four. A trace count at the faces of a tetrahedron and a parity constraint allow at most two of those faces to have incidence greater than two. The local branching exclusions then show that every link on eleven neighbours is unbranched. Its graph has no universal vertex by compatible cone replacement. The link is a closed orientable surface with eleven vertices and either 33 or 39 edges.

The two surface cases and their actual exterior tetrahedral completions are excluded by one Boolean instance with signed incidence and binary boundary-rank bounds. The replay regenerates the base clauses and independently checks 54,522 rank clauses and 120,827 reverse unit propagation additions. The argument excludes degree eleven after graph-preserving reduction, hence also before reduction. [Proof, exact replay source and verification](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7625404806)

A hypothetical detector also admits a three-dimensional model on the same fourteen vertices with rational Betti numbers $(1,3,b_2,1)$ and $b_2\ge4$. The older degree-eleven bound already forces the first homology of the flag complex of the support graph to vanish. Boundaries of missing clique triangles then span first homology. Attaching chosen triangles reduces first Betti number to three while preserving a nonzero triple, second homology and the original top cycle. The torus-ring theorem rules out $b_2=3$. The fourteen-vertex case was later excluded. See the [sharp fifteen-vertex bound](../Topology/trureturing2026triplecupbound.md). [Triangle-attachment argument](https://github.com/the-omega-institute/trureturing-requests/issues/1120#issuecomment-7625404806)

[Earlier degree bound and the torus-ring theorem](../Topology/leelimnevo2026minimumtorus.md)
