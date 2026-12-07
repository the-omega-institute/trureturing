---
slug: beaton-cameron-2022-triangle-free-independence-order
bibkey: beatoncameron2022largestindependenceroot
doi: 10.30538/psrp-odam2022.0077
url: https://arxiv.org/abs/2006.05511v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.beaton_cameron
---

# Beaton–Cameron Conjecture 5.5 on triangle-free graphs

## Problem

Iain Beaton and Ben Cameron state Conjecture 5.5 in §5, printed p. 23 of arXiv:2006.05511v2. It asks whether $P_n\preceq G\preceq B_n$ for every nonempty connected triangle-free simple graph $G$ on $n$ vertices, where $P_n$ is the path and $B_n=K_{\lceil n/2\rceil,\lfloor n/2\rfloor}$. In terms of the independence polynomial $I$ and its greatest real zero $\xi$, this means $I(P_n,x)\ge I(G,x)$ for every $x\in[\xi(G),0]$ and $I(G,x)\ge I(B_n,x)$ for every $x\in[\xi(B_n),0]$. [Conjecture 5.5](https://arxiv.org/pdf/2006.05511v2#page=23) · [Order definition, p. 3](https://arxiv.org/pdf/2006.05511v2#page=3) · [Preregistration #41231](https://github.com/the-omega-institute/trureturing/issues/41231)

## Motivation

The inequalities compare the polynomial values throughout their respective intervals and imply $\xi(P_n)\le\xi(G)\le\xi(B_n)$. The conjecture extends the paper's result for connected bipartite graphs to connected triangle-free graphs, including those with odd cycles. [ArXiv v2, §5](https://arxiv.org/pdf/2006.05511v2#page=23)

## Gap

The upper comparison requires a pointwise bound down to $\xi(B_n)$ for all triangle-free graphs. The lower comparison follows from the spanning-tree argument in §5. [ArXiv v2, §5](https://arxiv.org/pdf/2006.05511v2#page=23)

## Route

Take the maximum greatest root $r$ over nonempty triangle-free graphs of order at most $n$. On $[r,0]$, induced deletion increases the polynomial evaluation weakly. Merge nonadjacent classes of vertices with identical open neighborhoods within each class into the class whose neighborhood deletion gives the larger evaluation. The merging inequality weakly decreases the evaluation, and the number of classes decreases. Triangle-freeness leaves at most two parts in the resulting complete multipartite graph. Balancing those parts weakly decreases the evaluation. A graph attaining $r$, padded with isolates to order $n$ if needed, forces $I(B_n,r)=0$ and hence $r=\xi(B_n)$.

For the lower comparison, a spanning tree $T$ gives $P_n\preceq T\preceq G$. The root inequality $\xi(T)\le\xi(G)$ permits both pointwise comparisons on $[\xi(G),0]$. The Lean proof uses edge addition for the spanning-tree comparison and a nonnegative pendant-arm transfer along a rooted sequence reaching a path. [Proof note](../Library/TriangleFreeGraphs/beatoncameron2022largestindependenceroot.md) · [ArXiv v2, Theorems 2.2 and 3.6 and §5](https://arxiv.org/pdf/2006.05511v2)

## Falsifier

A nonempty connected triangle-free simple graph $G$ and a point in $[\xi(G),0]$ with $I(P_n,x)<I(G,x)$ would falsify the lower clause. A nonempty triangle-free simple graph $G$ and a point in $[\xi(B_n),0]$ with $I(G,x)<I(B_n,x)$ would falsify the stronger upper theorem and would also falsify the upper clause of Conjecture 5.5 if $G$ were connected.

## Evidence

The Lean theorem `beaton_cameron` proves both comparisons on their full closed intervals. The separate upper theorem also applies to disconnected nonempty triangle-free graphs. [Lean theorem](../D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron.lean) [Proof note](../Library/TriangleFreeGraphs/beatoncameron2022largestindependenceroot.md)

## Triage

The full conjunction has a Lean proof. The result is staged for freezing. [Preregistration #41231](https://github.com/the-omega-institute/trureturing/issues/41231)

## ASSUMED-UNVERIFIED

The preregistration's edition comparison reports that the journal PDF includes the lead-in and omits the displayed conjecture. The exact statement and numbering are verified against the versioned arXiv PDF. The documented literature search found no prior proof of the full upper interval comparison in the sources checked. Completeness and publication priority remain unverified. [ArXiv v2, §5](https://arxiv.org/pdf/2006.05511v2#page=23) · [Journal edition](https://doi.org/10.30538/psrp-odam2022.0077) · [Preregistration #41231](https://github.com/the-omega-institute/trureturing/issues/41231)
