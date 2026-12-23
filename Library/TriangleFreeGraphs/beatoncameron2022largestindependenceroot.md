---
bibkey: beatoncameron2022largestindependenceroot
authors: "Iain Beaton and Ben Cameron"
year: 2022
title: On the largest real root of the independence polynomial of a unicyclic graph
doi: 10.30538/psrp-odam2022.0077
url: https://arxiv.org/abs/2006.05511v2
claim: "Conjecture 5.5 in arXiv v2 states that every nonempty connected triangle-free simple graph G on n vertices satisfies P_n ≼ G ≼ K_{⌈n/2⌉,⌊n/2⌋} in the independence-polynomial order."
strata_touched:
  - D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron
license: citation-only
triage: anchor
---

# The independence order on triangle-free graphs

## Verified locator

DOI: 10.30538/psrp-odam2022.0077

Source: https://arxiv.org/abs/2006.05511v2

In arXiv v2, Conjecture 5.5 appears in §5, printed p. 23, and the independence-polynomial order is defined in §2, printed p. 3.

Beaton and Cameron state Conjecture 5.5 in §5, printed p. 23 of arXiv:2006.05511v2. For every nonempty connected triangle-free simple graph $G$ on $n$ vertices, it asks for $P_n\preceq G\preceq B_n$, where $P_n$ is the path and $B_n=K_{\lceil n/2\rceil,\lfloor n/2\rfloor}$. Write $I(H,x)$ for the independence polynomial of $H$ and $\xi(H)$ for its greatest real zero. The two inequalities are
\[
\begin{aligned}
I(P_n,x)&\ge I(G,x) &&\text{for }x\in[\xi(G),0],\\
I(G,x)&\ge I(B_n,x) &&\text{for }x\in[\xi(B_n),0].
\end{aligned}
\]
Both intervals include their endpoints. [Conjecture 5.5](https://arxiv.org/pdf/2006.05511v2#page=23) · [Order definition, p. 3](https://arxiv.org/pdf/2006.05511v2#page=3)

The DOI identifies the journal edition. The edition comparison recorded in the preregistration reports that its PDF retains the lead-in to the conjecture and omits the displayed statement. The versioned arXiv PDF supplies the statement and numbering quoted here. [Journal edition](https://doi.org/10.30538/psrp-odam2022.0077) · [Preregistration #41231](https://github.com/the-omega-institute/trureturing/issues/41231)

## Upper comparison

The upper comparison holds for every nonempty triangle-free simple graph of order $n$, including disconnected graphs.

Fix $n\ge1$, and let $r$ be the maximum of $\xi(H)$ over nonempty triangle-free graphs of order at most $n$, taken up to isomorphism. This finite family includes the one-vertex graph, so $-1\le r<0$. Every polynomial in the family is nonnegative on $[r,0]$, as is the empty graph's polynomial $1$. For $x$ on this interval the vertex-deletion identity $I(H,x)=I(H-v,x)+xI(H-N[v],x)$ implies that induced deletion can only increase the evaluation.

At a fixed $x\in[r,0]$, choose two distinct, mutually nonadjacent classes of vertices with identical open neighborhoods within each class. Let their sizes be $a,b$, put $u=1-(1+x)^a$ and $v=1-(1+x)^b$, and delete both classes to obtain $R$. Write $p_A,p_B,p_{AB}$ for the evaluations on $R$ with the first, second, or both neighborhoods deleted, respectively. Then $p_{AB}\ge m=\max(p_A,p_B)$ by induced deletion. Replace the two classes by one independent class with the neighborhood attaining $m$, obtaining $H'$. Partitioning independent sets by which classes they meet gives
\[
I(H,x)-I(H',x)=u(m-p_A)+v(m-p_B)+uv(p_{AB}-m)\ge0.
\]
The replacement preserves triangle-freeness. Each other class stays together, and the two chosen classes coalesce, so the number of classes strictly decreases. When no further merge is possible the classes form a complete multipartite graph. Triangle-freeness allows at most two parts, with the edgeless case represented by an empty second part.

Write $t=1+x\in[0,1]$. The evaluation of $K_{a,b}$ is $t^a+t^b-1$. For $a\ge b+2$, transferring one vertex from the larger part to the smaller decreases the evaluation by $(1-t)(t^b-t^{a-1})\ge0$. Iterating gives $I(G,x)\ge I(B_n,x)$ on $[r,0]$. Apply this inequality at $r$ to a graph attaining $r$. In Lean the maximum ranges over graphs and induced domains on the fixed carrier. Apply the pointwise bound to the graph with all vertices outside the maximizing domain isolated. Adjoining these isolates multiplies the polynomial by a power of $1+x$ and preserves its zero at $r$. Consequently $I(B_n,r)\le0$, while $I(B_n,r)\ge0$ by the definition of $r$. Thus $\xi(B_n)=r$, giving the full claimed interval.

## Lower comparison

Choose a spanning tree $T$ of $G$. Subgraph monotonicity gives $T\preceq G$, with equality allowed when $T=G$. The path is minimal among trees of order $n$, so $P_n\preceq T$. Since $T\preceq G$ implies $\xi(T)\le\xi(G)$, both inequalities apply on $[\xi(G),0]$. The arXiv paper already gives this argument in §5 for the lower comparison using connectedness. [Theorem 2.2, Theorem 3.6, and §5](https://arxiv.org/pdf/2006.05511v2)

The Lean proof applies the edge-addition identity on the common interval of all subgraphs to compare the spanning tree with the original graph. It then uses the rooted terminal-leaf moves reaching a path. For two pendant arms of lengths $a\ge b\ge 1$, let $A$ and $C$ be the evaluations of the cores in the root-excluded and root-included terms. Deletion isomorphisms give the same cores before and after the move, including the case $b=1$ when the shorter arm disappears. The change in evaluation is
\[
x^2(-x)^{b-1} I(P_{a-b-1},x)(C-A),
\]
where the path factor is $1$ for $a=b$. Induced-domain nonnegativity gives the sign of the path factor, and induced deletion gives $C\ge A$. Thus each move increases the evaluation weakly throughout the source tree's closed interval. Comparing the greatest roots keeps that interval available through the chain. The two bounds are formalized together in `beaton_cameron`. [Lean theorem](../../D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.lean)

The literature search recorded in the preregistration found no prior proof of the full upper interval comparison in the sources checked. Broader coverage and publication priority remain unverified. [Preregistration #41231](https://github.com/the-omega-institute/trureturing/issues/41231) · [Problem record](../../Problems/beaton-cameron-2022-triangle-free-independence-order.md)
