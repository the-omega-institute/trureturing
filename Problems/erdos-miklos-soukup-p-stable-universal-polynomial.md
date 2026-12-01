---
slug: erdos-miklos-soukup-p-stable-universal-polynomial
bibkey: erdos2025fullygraphic
doi: 10.1016/j.aam.2024.102805
url: https://arxiv.org/abs/2405.12013v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Cographs/CographSeinsche
---

# No universal polynomial for arbitrary P-stable families

## Problem

For a graphic degree vector $D$ of length $n$, let $G(D)$ be the set of
simple graphs on the fixed labels $[n]=\{1,\ldots,n\}$ realizing its
prescribed degrees. Invalid or nongraphic vectors have empty realization
sets. The downward ratio in Eq. (1) is

$$
\partial(D)=\frac{\sum_{i<j}|G(D-e_i-e_j)|}{|G(D)|},
$$

where $e_i$ is the unit vector at label $i$. A family $\mathcal F$ is
P-stable if some polynomial $q_{\mathcal F}$ in $n$ bounds $\partial(D)$
on every graphic $D\in\mathcal F$. Conjecture 6.1 asks for one polynomial
$p_*$ bounding $\partial(D)$ on all but finitely many graphic members of
each P-stable family. It also asks the restricted question for P-stable
simple regions, the unions of boxes with a fixed length and degree sum
and upper and lower degree bounds as in (SR).
[Erdős, Miklós and Soukup, Eq. (1), (SR) and Conjecture 6.1](../Library/GraphInvariants/erdos2025fullygraphic.md)

For each integer $d\ge0$, there is a P-stable family $\mathcal F_d$ of
graphic sequences of unbounded lengths such that for every real
polynomial $p$ of degree at most $d$, every sufficiently long member
$D$ satisfies $\partial(D)>p(|D|)$. This refutes the arbitrary-family
clause, including its allowance of family-dependent finite exceptions.
The restricted question for P-stable simple regions remains open.

## Motivation

The split half-graph in Lemma 5.9 supplies an exponentially large
upward ratio. Adjoining prescribed universal vertices preserves the
entire upward ratio and makes the length adjustable. Complementation
exchanges upward and downward perturbations, and induced restriction
deletes the padding labels. The frozen cograph module provides related
graph operations, including the identity that complement commutes with
induced restriction.
[CographSeinsche](../D5/S3/Combinatorics/Graph/Cographs/CographSeinsche.lean)

## Gap

A large ratio in a non-P-stable family does not test the conjecture.
The counterfamily must itself obey one polynomial bound and have
infinitely many members above each proposed bound of degree at most $d$.
For simple regions, filling out the degree boxes introduces additional
sequences whose P-stability would also need to be controlled. The
construction below controls the selected sequences.

## Route

### Comparing the perturbations

Write $U(D)$ and $V(D)$ for the upward and downward ratios obtained
by summing over unordered pairs of distinct labels. Write $W(D)$ for
the sum over ordered distinct labels $(i,j)$ with $i$ decreased and $j$
increased, again divided by $g=|G(D)|>0$. Different pairs in each sum
give distinct labeled degree vectors. A graph has only one such
vector, so the counts are those of disjoint unions, with $V(D)=\partial(D)$.
A permutation of the labels bijects the base realization sets and
permutes the perturbation indices. Sorting a family member therefore
preserves all three ratios.

Theorem 6.2(a,c), divided by $g$, gives

$$
\max(U,V)\le n^2(W+1),\qquad W\le(n^4+n^2)\min(U,V).
\tag{1}
$$

For the first inequality, an upward realization at $i,j$ containing
$ij$ becomes a base realization upon deletion of that edge. If $ij$
is absent, delete an incident edge $ik$. Such an edge exists since
the degree at $i$ was increased, and the result is mixed at $k,j$.
Use a fixed choice of indices and edge whenever there is a choice.
The output and the deleted edge determine the input, giving at most
$n^2$ possibilities per output. Complementation turns the upward
comparison into the downward one.

For the mixed comparison, take a realization with degrees $d_i-1$
and $d_j+1$ at $i$ and $j$. If $ik$ is absent for some $k\ne i,j$,
add $ik$ to obtain an upward realization at $j,k$. Otherwise $i$ is
adjacent to all other vertices except $j$, since its perturbed degree is
at most $n-2$. Vertex $j$ has $d_j+1$ neighbors and at least one is
nonuniversal. If every neighbor were universal, each would have the
same degree $n-1$ in the base vector and would force at least $d_j+1$
neighbors at $j$ in every base realization. Choose a nonuniversal
neighbor $k$ and a vertex $\ell\ne k$ nonadjacent to $k$. The four
labels are distinct since $k$ is adjacent to both $i$ and $j$. Add
$ij$, remove $jk$ and add $k\ell$. The output is upward at $j,\ell$.
The output together with the added edge in the first case or the ordered
quadruple in the second recovers the input. These records give at most
$n^2+n^4$ possibilities. Applying the same argument to complements
gives the downward bound and thus the minimum in (1).
[Erdős, Miklós and Soukup, Appendix, Theorem 6.2(a,c)](https://arxiv.org/pdf/2405.12013v2#page=22)

For $n\ge1$, substituting the second bound into the first gives

$$
U\le n^6(2V+1),\qquad V\le n^6(2U+1).
\tag{2}
$$

For instance, $U\le(n^6+n^4)V+n^2\le n^6(2V+1)$, and the estimate
for $V$ follows by interchanging $U$ and $V$.

### Half-graph and exact padding

Use labels $A_1,\ldots,A_m,B_1,\ldots,B_m$. Make the $B$ side a
clique, keep the $A$ side independent and include $A_iB_j$ exactly when
$i\le j$. The degrees are $m-i+1$ at $A_i$ and $m-1+j$ at $B_j$.
Thus the degree vector $h_m$, in the order
$B_m,\ldots,B_1,A_1,\ldots,A_m$, is Eq. (73). In every realization
$B_m$ is universal and $A_m$ has degree one, so its only neighbor is
$B_m$. Deleting both leaves the prescribed vector $h_{m-1}$ on the
other labels. The edge at $m=1$ starts the induction proving uniqueness.

For $m\ge2$, choose a subset $S\subseteq\{2,\ldots,m-1\}$ and list
$\{1,m\}\cup S$ as $1=s_0<s_1<\cdots<s_r=m$. Add
$A_{s_{j+1}}B_{s_j}$ for $0\le j<r$ and delete $A_sB_s$ for
$s\in S$. The added edges were absent and the deleted edges were
present. Each internal row and column gains one edge and loses one.
The only degree increments are one at each of $A_m,B_1$, which are
the coordinates $2m,m$ in Eq. (73). The missing diagonal edges recover
$S$. The base count is one, giving

$$
R_m:=U(h_m)\ge 2^{m-2}.
\tag{3}
$$

This counts graphs from one summand. $R_m$ denotes the entire upward
ratio. Lemma 5.9 uses the same perturbation and gets a sharper exponential
lower bound via a bipartite realization count.
[Erdős, Miklós and Soukup, Lemma 5.9](https://arxiv.org/pdf/2405.12013v2#page=18)

For a graphic vector $D$ of length $s$, define $J_tD$ by adding
$t\ge0$ prescribed new labels of degree $s+t-1$ and increasing every
old degree by $t$. Every new label is universal. Deletion of the
prescribed labels and adjoining them back with all incident edges are
inverse bijections on the base realization spaces. For an upward pair
of old labels the same maps are inverse bijections on the perturbed
spaces, including when both are empty. A pair containing a new label
would prescribe degree $s+t$ at that label and contributes zero.
Summing the termwise identities and dividing by the unchanged positive
base count gives

$$
|J_tD|=s+t,\qquad U(J_tD)=U(D).
\tag{4}
$$

### The family for a prescribed degree

Fix $d\ge0$ and put $k=d+7$. By (3), $R_m\ge(2m)^k$ for all
$m\ge M$ for some $M\ge2$, since a fixed power of $m$ divided by
$2^m$ tends to zero. For $m\ge M$, set

$$
n_m=\lceil R_m^{1/k}\rceil,\qquad
t_m=n_m-2m,\qquad D_m=J_{t_m}h_m.
$$

Here $t_m\ge0$. The ceiling lies between $R_m^{1/k}$ and
$2R_m^{1/k}$ since $R_m^{1/k}\ge2m\ge1$. By (4),

$$
|D_m|=n_m\ge2m,\qquad 2^{-k}n_m^k\le U(D_m)=R_m\le n_m^k .
\tag{5}
$$

Let $\mathcal F_d$ consist of the sorted $D_m$ for $m\ge M$.
For a member of length $n$, (2) and (5) give

$$
\partial(D)\le n^6(2n^k+1)\le3n^{d+13},\qquad
n^{d+1}\le 2^k(2\partial(D)+1).
\tag{6}
$$

The first bound proves P-stability. For any
$p(X)=\sum_{i=0}^{d}a_iX^i$, put $C=\sum_{i=0}^d|a_i|$.
For $n\ge1$, $p(n)\le Cn^d$. If $\partial(D)\le p(n)$,
the second bound in (6) implies
$n^{d+1}\le2^k(2Cn^d+1)\le2^k(2C+1)n^d$ and hence
$n\le2^k(2C+1)$. This covers arbitrary real coefficients,
lower degrees and the zero polynomial. Since $n_m\ge2m$, there
are violations at unbounded lengths for any such $p$. A finite set
of exceptions has bounded lengths. Choosing $d$ to bound the degree
of a proposed $p_*$ completes the refutation.

## Falsifier

The padding identity concerns the upward ratio. For $D=(1,1)$, the
unique realization is an edge and $\partial(D)=1$. Adding one universal
label gives $(2,2,2)$, also with a unique realization. All three
downward pairs give a labeled two-edge path, so $\partial(J_1D)=3$.
Downward transfer in the proof requires (2).

## Evidence

Standalone Lean checks establish the fixed-label realization bijection,
the unnormalized upward-sum equality and the normalized rational
ratio identity for any finite set of prescribed padding labels.
They also establish the four-vertex case with one additional label by
specialization. Exhaustive enumeration for this case has $54$ graphic
labeled vectors and zero mismatches in the denominator or cross product.

The separate standalone scale check proves the degree-wise family
construction and the refutation with finite exceptions under explicit
graph inputs. These are (1), (3), and (4) for the graphic carrier.
The proof above supplies the graph inputs in prose. The scale check
treats them as hypotheses and is independent of the compiled padding
module. Both checked axiom closures consist of `propext`,
`Classical.choice` and `Quot.sound`.
[Problem and proof statement](https://github.com/the-omega-institute/trureturing/issues/37057#issuecomment-7299001609)

## Triage

The unrestricted clause has a counterfamily for each degree. Theorem 1.3
of Erdős, Lippner, Nevo and Soukup (2025) gives $U(D)\le3n^{13}$ in
fully graphic simple boxes. Thus every graphic member of a union of such
boxes satisfies $\partial(D)\le 6n^{19}+n^6$ by (2). A fully graphic
simple region is such a union. The general question for P-stable simple
regions, which can contain nongraphic sequences, remains open.
[Erdős, Lippner, Nevo and Soukup, Theorem 1.3](https://arxiv.org/pdf/2511.13564v1#page=4) ·
[Issue #37057](https://github.com/the-omega-institute/trureturing/issues/37057)

## ASSUMED-UNVERIFIED

Publication priority for exact-ratio rescaling and the resulting
quantifier reversal is unverified. The source note credits the published
half-graph count, the comparison theorem and the related
Tyshkevich-product construction.
[Source note and priority scope](../Library/GraphInvariants/erdos2025fullygraphic.md#related-results-and-priority)
