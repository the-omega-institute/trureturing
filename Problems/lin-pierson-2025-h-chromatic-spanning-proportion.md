---
slug: lin-pierson-2025-h-chromatic-spanning-proportion
bibkey: linpierson2025distinguishability
doi: 10.48550/arXiv.2511.08665
url: https://arxiv.org/abs/2511.08665v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/DichromaticPartitionExpansion
---

# The spanning proportion in Lin–Pierson Question 4.2.10

## Problem

Fix $n\ge1$. For finite, undirected, loopless $n$-vertex graphs $G,H$,
Lin and Pierson define $X_G^H$ by summing the monomials of graph
homomorphisms $G\to H$ over all bijective labelings of the target.
Their Question 4.2.10 asks for the asymptotic behavior of $p_H(n)$,
the proportion of simple target isomorphism classes for which the
functions $X_G^H$ span the degree-$n$ homogeneous symmetric functions
$\Lambda^n_{\mathbb Q}$ as $G$ ranges over all simple graphs of order $n$.
[Question 4.2.10, p. 31](https://arxiv.org/pdf/2511.08665v1#page=31) ·
[Source note](../Library/Algebra/linpierson2025distinguishability.md)

## Motivation

The source conjectures $p_H(n)\to1$. The frozen dichromatic partition
expansion groups graph colorings by their vertex partitions. The
fiber-size expansion here uses the analogous grouping for
homomorphisms into a fixed graph.

## Gap

The spanning conditions in §4.2 treat specific families. The limit
requires a sufficient condition that holds for almost every target
isomorphism class, together with an estimate on the fraction excluded
by that condition. The proof also has to connect its auxiliary basis to
actual $n$-vertex source graphs.

## Route

Let $u_n$ count the isomorphism classes of simple graphs of order $n$.
Every point-determining simple graph of positive order is a spanning
target. In particular $p_H(1)=1$ and, for $n\ge2$,
$$
0\le 1-p_H(n)\le\min\!\left\{1,\frac{(n-1)u_{n-1}}{u_n}\right\},
\qquad
\frac{(n-1)u_{n-1}}{u_n}\sim n(n-1)2^{-(n-1)}.
$$
This proves $p_H(n)\to1$. The proof also gives
$1-p_H(n)\le 4n(n-1)2^{-n}$ for $n\ge25$.

### Fiber counts and exact pullbacks

Fix an $n$-vertex target $H$. For each partition $\mu\vdash n$, let $D_\mu(G)$ be the number of graph homomorphisms $f:G\to H$ whose nonempty fibers have sizes $\mu$ as a multiset. Write $\ell(\mu)$ for the number of parts and $r_j(\mu)$ for the multiplicity of $j$. Use the standard monomial symmetric function $m_\mu$, in which each distinct monomial occurs once. The definition of $X_G^H$ sums over homomorphisms $f:G\to H$ and bijections $\phi:V(H)\to[n]$, each term being $\prod_{v\in V(G)}x_{\phi(f(v))}$. For a fixed map of type $\mu$ and a fixed monomial of that type, the target vertices with $j$ preimages can be assigned to its variables of exponent $j$ in $r_j(\mu)!$ ways. The unused vertices can be labeled in $(n-\ell(\mu))!$ ways. Thus in $\Lambda^n_{\mathbb Q}$,

$$
X_G^H=\sum_{\mu\vdash n}s_\mu D_\mu(G)m_\mu,\qquad
s_\mu=(n-\ell(\mu))!\prod_{j\ge1}r_j(\mu)!>0. \tag{1}
$$

Each labeling term has degree $n$, and any permutation of the variables
permutes the bijective labelings in the sum. Every degree-$n$ partition
has length at most $n$, so each ordinary monomial symmetric function
has a representative monomial in those variables. The partition
coordinates therefore give the full degree-$n$ symmetric-function space.

Equation (1) is the ordinary monomial expansion of Eagles et al., Lemma 2
and Definition 3. The ordered distinct-index sum on p. 1 of Lin–Pierson v1
counts each monomial of type $\mu$ exactly $\prod_{j\ge1}r_j(\mu)!$ times as
written. In two variables its display for $(1,1)$ gives $2x_1x_2$.
The scale on p. 2 uses the once-per-monomial convention of (1).
These conventions differ by positive factors on the partition columns and
give the same rank. [Lin–Pierson, pp. 1–2](https://arxiv.org/pdf/2511.08665v1#page=1) ·
[Eagles et al., pp. 7–8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i1p28/pdf#page=7)

For the rest of the spanning argument, give all source graphs the same vertex set $[n]$. Every function $f:[n]\to V(H)$ defines a graph $F_f$ by the rule

$$
u\sim_{F_f}v\quad\Longleftrightarrow\quad f(u)\sim_H f(v).
$$

The equivalence holds for every $u,v$, including $u=v$, since both adjacency relations are irreflexive. Let $N_\mu(F)$ count functions of type $\mu$ with $F_f=F$. Write $G\supseteq F$ for $E(G)\supseteq E(F)$ on this fixed vertex set. The homomorphism condition is $F_f\supseteq G$, so

$$
D_\mu(G)=\sum_{F\supseteq G} N_\mu(F),\qquad
N_\mu(F)=\sum_{G\supseteq F}(-1)^{|E(G)\setminus E(F)|}D_\mu(G). \tag{2}
$$

For the second identity, a map with $F_f\not\supseteq F$ contributes nothing. For a map with $F_f\supseteq F$, the supergraphs $G$ in which it is a homomorphism correspond to the subsets of $E(F_f)\setminus E(F)$. The sum of their signs is $1$ if this set is empty and $0$ otherwise. This calculation uses individual labeled supergraphs.

### A point-determining chain and a triangular matrix

A graph is **point-determining** if distinct vertices have distinct open neighborhoods. Vertices with the same open neighborhood are nonadjacent in a simple graph. Such a pair of distinct vertices is called a pair of *false twins*.

**Deletion lemma (Sumner).** A nonempty point-determining simple graph has a vertex whose deletion leaves a point-determining induced subgraph. [Sumner](https://doi.org/10.1016/0012-365X(73)90109-X) ·
[Hell and Hernández-Cruz, §2, Theorem 1](https://arxiv.org/pdf/1308.0377v1#page=2)

*Adjacency-row proof.* Let $J$ have $k\ge1$ vertices and write $a_v\in\{0,1\}^{V(J)}$ for the adjacency row of $v$. The span over $\mathbb Q$ of all differences $a_x-a_y$ has dimension at most $k-1$, since the $k-1$ differences with a fixed row generate it. If deleting $i$ destroys point determination, two distinct remaining vertices $x,y$ have rows agreeing off coordinate $i$. Their original rows are distinct, so $a_x-a_y=\pm e_i$, where $e_i$ is the $i$th coordinate vector. If every deletion destroyed point determination, the span would contain all $k$ coordinate vectors. This contradicts the dimension bound. $\square$

When $H$ is point-determining, iterate deletion to obtain induced point-determining subgraphs $J_1\subset J_2\subset\cdots\subset J_n=H$ with $|V(J_k)|=k$.

For each $\lambda=(\lambda_1,\ldots,\lambda_k)\vdash n$, order $V(J_k)=\{v_1,\ldots,v_k\}$. Partition $[n]$ into blocks $B_1,\ldots,B_k$ with $|B_i|=\lambda_i$. Let $F_\lambda$ be the graph formed by replacing $v_i$ with the independent set $B_i$, with all edges between $B_i$ and $B_j$ present exactly when $v_i\sim_{J_k}v_j$. The neighborhood of any member of $B_i$ is $\bigcup_{v_j\in N_{J_k}(v_i)}B_j$. The blocks are disjoint and nonempty, so distinct neighborhoods in $J_k$ give distinct unions. Thus the blocks are precisely the equivalence classes of vertices of $F_\lambda$ with equal open neighborhoods.
This is the point-determining block decomposition used by Read and stated by
Gessel and Li in Theorem 2.2. [Gessel–Li, Theorem 2.2](https://arxiv.org/pdf/0705.0042v2#page=7)

Suppose $F_f=F_\lambda$. Two vertices in one fiber of $f$ have the same open neighborhood in $F_f$, since adjacency to any other vertex is determined by their common image. Each fiber is therefore contained in a block. It follows that $\mu=\operatorname{type}(f)$ refines $\lambda$ in the sense that it is obtained by splitting individual parts of $\lambda$ and then sorting. In particular

$$
N_\mu(F_\lambda)\ne0\ \Longrightarrow\
\ell(\mu)\ge k,\qquad
N_\mu(F_\lambda)\ne0,\ \ell(\mu)=k\ \Longrightarrow\ \mu=\lambda. \tag{3}
$$

In the equal-length case, each block is exactly one fiber. The distinct images of the $k$ blocks then define an induced embedding $J_k\hookrightarrow H$, meaning an injection preserving both edges and nonedges. Conversely each such embedding gives exactly one map constant on the prescribed blocks with pullback $F_\lambda$. The diagonal is therefore

$$
N_\lambda(F_\lambda)=\#\operatorname{IndEmb}(J_k,H)>0, \tag{4}
$$

with the inclusion giving positivity. The count is of embeddings into the fixed target and applies to the prescribed blocks even when some block sizes coincide. The first and last diagonal entries of the $N$-matrix are $n$ and $|\operatorname{Aut}(H)|$, respectively.

Order partitions by nondecreasing length and use the same tie-breaking in rows and columns. By (3) and (4), the matrix with rows $\lambda$, columns $\mu$, and entries $N_\mu(F_\lambda)$ is upper triangular with positive diagonal. By (1) and (2), the corresponding alternating sums

$$
Y_\lambda=\sum_{G\supseteq F_\lambda}(-1)^{|E(G)\setminus E(F_\lambda)|}X_G^H
$$

have coefficient matrix $s_\mu N_\mu(F_\lambda)$ in the $m_\mu$ basis. The positive scalars $s_\mu$ preserve invertibility. The $Y_\lambda$ therefore form a basis, and the original functions $X_G^H$ span. More precisely, expanding the nonzero determinant of the $Y_\lambda$ by multilinearity gives a choice of one supergraph $G_\lambda\supseteq F_\lambda$ per row whose functions form a basis. Each chosen graph has exactly $n$ vertices. Isomorphic sources give identical functions, so the chosen graphs also represent distinct isomorphism classes.

### Counting unlabeled targets

For $n=1$, the unique graph $K_1$ gives $X_{K_1}^{K_1}=m_{(1)}$, so $p_H(1)=1$. For $n\ge2$, every nonspanning target has a pair of false twins by the spanning theorem. Every graph $H$ with such a pair $v,w$ can be obtained from $H-w$ by adding a copy of $v$ with exactly its open neighborhood and no edge to $v$. For each isomorphism class of $(n-1)$-vertex graphs, choose a representative. Copying one of its $n-1$ vertices gives at most $n-1$ different isomorphism classes, and this procedure covers every $n$-vertex class with false twins. Consequently

$$
u_n\bigl(1-p_H(n)\bigr)\le (n-1)u_{n-1}. \tag{5}
$$

Dividing by $u_n$ and using $1-p_H(n)\le1$ gives the all-orders bound.

Pólya's classical graph enumeration gives the unlabeled total and its leading asymptotic, as presented in Flajolet and Sedgewick, Example II.5. The following estimate gives the cutoff used here. Let $M_m=\binom m2$ and let $o_E(\pi)$ count the orbits of $\pi\in S_m$ on the unordered pairs of distinct vertices. An edge set fixed by $\pi$ is a union of these orbits. [Flajolet–Sedgewick, pp. 105–106](https://ac.cs.princeton.edu/home/AC.pdf#page=119)

By Burnside’s lemma,

$$
u_m=\frac{2^{M_m}}{m!}(1+R_m),\qquad
R_m=\sum_{\pi\in S_m\setminus\{\mathrm{id}\}}2^{o_E(\pi)-M_m}. \tag{6}
$$

If $\pi$ moves $s$ vertices, a fixed unordered pair consists either of two fixed vertices or of a transposition of $\pi$. Thus the number of fixed pairs is at most $\binom{m-s}{2}+s/2$. Each other orbit accounts for at least two pairs and contributes at least half of its size to $M_m-o_E(\pi)$. It follows that

$$
M_m-o_E(\pi)
\ge \frac12\left(M_m-\binom{m-s}{2}-\frac{s}{2}\right)
=\frac{s(2m-s-2)}{4}
\ge\frac{s(m-2)}{4}.
$$

There are at most $\binom ms s!\le m^s$ permutations moving $s$ vertices. A nonidentity permutation moves at least two. For $t_m=m\,2^{-(m-2)/4}<1$, this gives

$$
0\le R_m\le \sum_{s=2}^{m}t_m^s\le\frac{t_m^2}{1-t_m}. \tag{7}
$$

Since $t_{m+1}/t_m\to 2^{-1/4}<1$, we have $t_m\to0$ and hence $R_m\to0$. Combining (5) and (6) gives

$$
1-p_H(n)\le n(n-1)2^{-(n-1)}
      \frac{1+R_{n-1}}{1+R_n}
 =(1+o(1))\,n(n-1)2^{-(n-1)}.
$$

The bound tends to zero. The asymptotic equivalence applies to $(n-1)u_{n-1}/u_n$.

For the explicit estimate, $t_{m+1}/t_m=(m+1)/(m\,2^{1/4})\le(25/24)2^{-1/4}<1$ for $m\ge24$, where the strict inequality follows from $25^4<2\cdot24^4$. Also $t_{24}=3/(4\sqrt2)<3/5$, since $25<32$. It follows from (7) that $R_m<9/10$ for $m\ge24$, because $(3/5)^2/(1-3/5)=9/10$. For $n\ge25$ we can then use $1+R_{n-1}<2$ and $1+R_n\ge1$ to obtain $1-p_H(n)\le4n(n-1)2^{-n}$.

## Falsifier

A simple point-determining target $H$ for which the rational fiber-count
matrix has rank below the number of partitions of its order would
refute the sufficient condition. A class count of nonspanning targets
greater than $(n-1)u_{n-1}$ at any order $n\ge2$ would refute the finite
bound.

## Evidence

Exact finite computations give spanning totals $1/1$, $1/2$, $2/4$,
$7/11$, and $27/34$ at orders one through five. The results at orders
two through five agree with Lin and Pierson's table. All 16
isomorphism classes of point-determining targets at order five
have rank seven over $\mathbb Q$ in the seven fiber-partition
coordinates. They account for 588 labeled targets. Across all 34
isomorphism classes at order five, 27 have rank seven, including 11
classes with repeated open neighborhoods. The finite check uses a representative
of each source and target isomorphism class, and relabeling preserves all
fiber counts. Enumeration by exact pullbacks and enumeration by testing
the edges of each source separately agree on the coefficient matrices
and ranks. Nonzero minors and independent rational right-kernel vectors
certify the ranks in the finite computation. [Finite-rank results](https://github.com/the-omega-institute/trureturing/issues/36994#issuecomment-7298032833) ·
[Lin–Pierson table, p. 31](https://arxiv.org/pdf/2511.08665v1#page=31)

The Lean development proves the all-orders spanning criterion, class-count
limit, and upper bounds through the labeling sum's monomial coefficients.
The small-order table rests on the exact computation above.
[Lean development](../D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.lean) ·
[All-order argument](https://github.com/the-omega-institute/trureturing/issues/36994#issuecomment-7297852131)

## Triage

Theorem candidate for Question 4.2.10, with a complete mathematical
proof of the convergence and an explicit upper bound on the
exceptional proportion.

### What the settlement shows

#### An additional sufficient condition for Question 4.2.9

Question 4.2.9 asks both for further necessary or sufficient conditions and for a uniform necessary-and-sufficient characterization. Point determination answers the request for a further sufficient condition uniformly at every order.

The source already proves spanning for a target containing an $n$-clique
(Proposition 4.2.1) and for a disjoint union of cliques with at least one
clique of size at least three and at most $\lceil n/2\rceil$ singleton
components (Proposition 4.2.2). The former reduces to $K_n$ at equal order
for simple targets. In the latter family the singleton components are
the only possible repeated open neighborhoods. In particular
$K_3\sqcup 2K_1$ meets Proposition 4.2.2 and already gives a spanning
target with false twins. For targets of arbitrary order, the source
also observes that at least $n$ target vertices are necessary, since
$m_{(1^n)}$ requires an injective homomorphism. This size condition is
automatic here. [§4.2, pp. 24–26](https://arxiv.org/pdf/2511.08665v1#page=25)

The source excludes edgeless targets of order at least two, stars of
order at least three, and $kK_2\sqcup(n-2k)K_1$ for
$k\le\lfloor n/4\rfloor-1$ (Proposition 4.2.3). It gives codimension one
for $K_n$ minus one edge (Proposition 4.2.4) and computes the rank for
$K_n$ with a matching removed (Proposition 4.2.6). Proposition 4.2.5 uses
a false-twin pair together with vertex transitivity of the graph after
deleting one twin. Deleting either of the two false twins in the
cloned-$P_4$ example below leaves $P_4$, which has vertices of two
different degrees. Propositions 4.2.7 and 4.2.8 allow loops on the
target and address a separate graph convention.
[§4.2, pp. 26–30](https://arxiv.org/pdf/2511.08665v1#page=26)

For example, the loopless path $P_n$ is point-determining for every $n\ge4$. Its endpoints have different singleton neighborhoods, and its interior vertices have different pairs of neighbors, as seen from the smaller index in each pair along the path. For $n\ge7$ this gives connected, noncomplete examples beyond the explicit positive cases in §4.2. They have no $n$-clique, are outside the disjoint-union-of-cliques family, and have no loops.

A spanning target can also have false twins. Construct $H$ from $P_4$ by taking vertices $1,2,3,4$ in path order and adding a fifth vertex adjacent only to $2$. Vertices $1$ and $5$ are false twins, and $H$ has exactly four distinct open neighborhoods. For the partitions of $5$ with length at most four, construct the $F_\lambda$ using an induced point-determining chain in that $P_4$. When $\lambda=(2,1,1,1)$, put the size-two block at vertex $2$. Equations (3) and (4) apply to these rows because each base $J_k$ is point-determining and induced in the target.

Add the row $F=H$ for $(1^5)$. In this column an exact map is a bijection, hence an isomorphism onto $H$, so its entry in the new row is $|\operatorname{Aut}(H)|>0$. For the earlier rows of length at most three, the column is zero because the number of distinct open neighborhoods differs from that of $H$. For the length-four row it is zero because the constructed graph has five edges, whereas $H$ has four. Thus the upper-left triangular minor for lengths at most four, together with the last column and row, gives a nonsingular matrix. Equations (1) and (2) again give spanning.

Both spanning examples with false twins show that point determination is sufficient and can fail for spanning targets. The exact order of $1-p_H(n)$ and a uniform structural characterization of spanning targets remain open in this account.

## ASSUMED-UNVERIFIED

The exact order and leading term of $1-p_H(n)$ and the uniform structural
characterization requested in Question 4.2.9 remain open.
