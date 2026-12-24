---
slug: hellmuth-2023-problem-2-isometric-hypercube
bibkey: hellmuth2023medico
doi: 10.48550/arXiv.2304.06453
url: https://arxiv.org/abs/2304.06453v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico
---

# Isometric hypercube embeddings of $K_{2,3}$-free $k$-median graphs

## Problem

Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu pose Problem 2 in §4, printed p. 10 of arXiv:2304.06453v1. [Preprint, Problem 2](https://arxiv.org/pdf/2304.06453v1#page=10)

> Is every $K_{2,3}$-free $k$-median graph an (isometric) subgraph of a median graph or a hypercube?

The journal version, §4, printed p. 15, asks the following. [Journal, Problem 2](https://amc-journal.eu/index.php/amc/article/download/3134/2095#page=15) · [Source note](../Library/Convexity/hellmuth2023medico.md)

> Is every $K_{2,3}$-free $k$-median graph an (isometric) subgraph of a hypercube?

Every finite connected simple graph with a medico vertex and no induced $K_{2,3}$ admits an injective map to a finite hypercube that preserves all graph distances. This gives the isometric reading for every $k\ge 1$, since a $k$-median graph has at least one medico vertex. The hypercube is a median graph, and distance preservation implies that the image is an induced subgraph, since adjacency is equivalent to distance one. The induced exclusion is the convention in §2 of the source. [Preprint, §2](https://arxiv.org/pdf/2304.06453v1#page=2) · [Preprint, Definition 3.1](https://arxiv.org/pdf/2304.06453v1#page=3)

## Motivation

A vertex $\mu$ is a medico if every triple of distinct vertices $\mu,x,y$ has a unique common vertex of the three shortest-path intervals $I_G(\mu,x)$, $I_G(\mu,y)$ and $I_G(x,y)$. If two entries coincide, the repeated vertex is the unique median by the interval definition. The frozen theorem `D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.convex_subgraph_has_medico` shows that having one medico passes to every nonempty geodesically convex subgraph of a connected graph. For Problem 2, the same rooted interval property gives shortest paths inside distance-ordered prefixes, as in the source's Lemma 5.2 on $\mu$-convex subgraphs. [Frozen Problem 3 theorem](../D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph.lean) · [Preprint, Lemma 5.2](https://arxiv.org/pdf/2304.06453v1#page=11)

## Gap

Yan, Xie, Huang and Xu prove in Theorem 1.3 that a finite $r$-regular $K_{2,3}$-free $k$-median graph is isomorphic to the entire cube $Q_r$. Their Lemma 4.2 uses regularity to make the correspondence between upper and lower wedges bijective, yielding upward square completion. For graphs of arbitrary degrees, the embedding needs an extension that preserves distances even to old vertices in the same layer as the new vertex. The distance argument uses uniqueness of rooted medians in addition to the predecessor label classification. [Yan et al., Theorem 1.3 and §4](https://arxiv.org/html/2612.06800v1#S1.Thmtheorem3)

## Route

Let $r(x)=d_G(\mu,x)$. For a median $m$ of $\mu,x,y$, the three interval equations give $d_G(x,y)=r(x)+r(y)-2r(m)$. Adjacent vertices therefore have opposite rank parity, and the distance triangle inequality puts them in consecutive layers. Start with $F(\mu)=\varnothing$ and insert the remaining vertices in nondecreasing rank. Before inserting $v$, the prefix contains every vertex of smaller rank and consists entirely of vertices of rank at most $r(v)$. Keep the invariant $d_G(x,y)=|F(x)\triangle F(y)|$ for all pairs in the prefix, so $|F(x)|=r(x)$ there.

A predecessor of $v$ is a neighbor $p$ of rank $r(v)-1$. For any old $x$, let $m$ be the median of $\mu,x,v$. Since $m\in I_G(\mu,v)$, equality $r(m)=r(v)$ would force $m=v$. Then $v\in I_G(\mu,x)$ together with $r(x)\le r(v)$ would force $x=v$, which is outside the old prefix. Hence $r(m)<r(v)$. Follow a shortest path from $v$ down toward $m$ and then on to $x$. Its first step is through a predecessor, and its length is $d_G(v,x)$. The triangle inequality bounds every other predecessor route from below by $d_G(v,x)$. Thus

$$
d_G(v,x)=\min_{p\text{ predecessor of }v}\bigl(1+d_G(p,x)\bigr).
$$

If there is a unique predecessor $p$, assign $F(v)=F(p)\cup\{i\}$ with $i$ absent from the union of all old labels. This adds exactly one to the symmetric-difference distance from $F(p)$ to each old label, as required by the minimum formula.

If there are two distinct predecessors $p,q$, their distance is two and their labels have equal size. Write $F(p)=C\cup\{a\}$ and $F(q)=C\cup\{b\}$ with distinct $a,b$ outside $C$. Their rooted median lies two layers below $v$, is adjacent to $p,q$, and has label $C$. Here the median label is the intersection of the two labels by the three interval equations in the symmetric-difference metric with empty root label. Any third predecessor has a label that differs from each of $F(p),F(q)$ by exchanging one coordinate. If it contained $C$, it would be adjacent to the median, giving three independent common neighbors of the median and $v$. The median and $v$ are nonadjacent by their rank difference, so the five vertices would induce a $K_{2,3}$. A label missing an element of $C$ must instead contain both $a,b$ and all but one element of $C$. Consequently, with $U=F(p)\cup F(q)$, every predecessor $t$ has label $U\setminus\{i_t\}$ for some $i_t\in U$. Distinct predecessors delete distinct coordinates because the old labeling is isometric.

Assign $F(v)=U$. For an old vertex $x$ with label $X$, the length of the route through $t$ is $|X\triangle U|$ if $i_t\notin X$ and $|X\triangle U|+2$ if $i_t\in X$. If $X$ contained every deleted coordinate, all predecessor routes would be shortest, and $x$ would differ from $\mu$ since $F(\mu)=\varnothing$. For each predecessor $t$, the rooted median of $\mu,x,t$ belongs to the old prefix because its rank is at most $r(t)$. Its label is $X\cap(U\setminus\{i_t\})$. It is also a median of $\mu,x,v$, since $t$ lies on shortest paths from both $\mu$ and $x$ to $v$. For $p\ne q$, the two intersections differ because $X$ contains both deleted coordinates. This contradicts the uniqueness of the median of the distinct triple $\mu,x,v$. Some route therefore has length $|X\triangle U|$, giving the required distance to $v$.

At the end of the finite induction, enumerate the finite union of the labels and encode each label by its Boolean indicator on those coordinates. The cube distance is Hamming distance, which equals the cardinality of the symmetric difference. Connectedness makes graph distance separate distinct vertices, so the encoding is injective.

## Falsifier

A finite connected simple graph with a medico vertex and no induced $K_{2,3}$ that admits no all-pairs distance-preserving map to a finite cube would refute the conclusion. The forbidden-subgraph hypothesis is necessary for the class as stated. The graph $K_{2,3}$ itself has two medico vertices, and the two vertices in its smaller part have three common neighbors. Two distinct vertices of a cube have at most two common neighbors. [Preprint, Figure 1(a)](https://arxiv.org/pdf/2304.06453v1#page=3)

## Evidence

The checked Lean endpoint `D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico` takes `[Finite V]`, `G.Connected`, `Medico G μ` and `¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndContained G`. It produces a natural number `n` and an embedding `encode : V ↪ (Fin n → Bool)` with `(hypercube n).dist (encode x) (encode y) = G.dist x y` for every `x y : V`. The frozen GID upon deposit is `D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.exists_isometric_hypercube_embedding_of_medico`. [Lean source](../D5/S3/Combinatorics/Graph/Distances/MedicoPartialCube.lean#L669)

## Triage

The theorem gives an isometric hypercube embedding for the finite connected induced-$K_{2,3}$-free class in Problem 2. [Issue #41956](https://github.com/the-omega-institute/trureturing/issues/41956)

## ASSUMED-UNVERIFIED

The bounded literature screen covered the original arXiv version, the journal version, Yan et al. arXiv:2612.06800v1 and the indexed citations of the original preprint. Yan et al. address Problem 1 in Theorem 1.2 and the regular case in Theorem 1.3. The screened sources yielded no solution of Problem 2 for arbitrary degrees. Literature priority outside that scope remains unverified. [Preprint](https://arxiv.org/abs/2304.06453v1) · [Journal DOI](https://doi.org/10.26493/1855-3974.3134.87b) · [Yan et al.](https://arxiv.org/abs/2612.06800v1) · [Indexed citations](https://www.semanticscholar.org/paper/CorpusID:258179022)
