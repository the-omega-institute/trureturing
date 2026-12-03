---
slug: manna-mandal-prime-index-hamiltonicity
bibkey: mannamandal2026primeindex
doi: 10.48550/arXiv.2611.27642
url: https://arxiv.org/pdf/2611.27642v1#page=15
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Walks/HamiltonianClosure
---

# H1 and H2 do not suffice for Hamiltonicity even when $K\ne 1$

## Problem

Pallabi Manna and Santanu Mandal ask the following in *On the prime index
elements graph of finite groups*, arXiv:2611.27642v1, §7.4, printed p. 15.

> **Problem 7.10.** Let $K$ be a nilpotent group of odd order. Are conditions (H1)
> and (H2), for all primes $p$ dividing $|K|$, sufficient for
> $\Gamma(K\times\mathbb{Z}_2)$ to be Hamiltonian? Does (H1) imply (H2), as it
> does for abelian Sylow subgroups (proof of Corollary 7.8(iii))? Does
> $\Gamma(K\times\mathbb{Z}_2)$ always have a Hamiltonian cycle when it has a
> Hamiltonian path?

The first question is the subject of this dossier. By Definition 1.1, the
vertices of $\Gamma(G)$ are the elements of the finite group $G$. Distinct
vertices are adjacent exactly when one generated cyclic subgroup is properly
contained in the other with prime relative index. [Problem 7.10](https://arxiv.org/pdf/2611.27642v1#page=15) ·
[Definition 1.1](https://arxiv.org/pdf/2611.27642v1#page=1)

The literal first question allows $K=1$. No prime divides $1$, so H1
and H2 are vacuous, and $\Gamma(C_2)$ is the two-vertex path, which the
paper identifies in Theorem 7.9(iii) and excludes from the Hamiltonian
cases in Corollary 7.8(i). The Lean claim asks about sufficiency for
$|K|>1$, the domain for $K$ in the conclusion of Theorem 7.6. The same
nontrivial counterexample also answers the literal first question.
[Corollary 7.8(i)](https://arxiv.org/pdf/2611.27642v1#page=14) ·
[Theorem 7.9(iii)](https://arxiv.org/pdf/2611.27642v1#page=15)

For each prime $p$ dividing $|K|$, let $P$ be the Sylow $p$-subgroup of $K$
and $m_p=|K|/|P|$. For cyclic $C\le P$, the number $c_P(C)$ counts cyclic
subgroups of $P$ having $C$ as a maximal subgroup. In particular,
$N_p(P)=c_P(1)$ counts the subgroups of $P$ of order $p$. The function
$\varphi$ is Euler's totient.

$$
\begin{aligned}
\text{(H1)}\quad &N_p(P)\le 2m_p,\\
\text{(H2)}\quad &c_P(C)\le 2\varphi(|C|)m_p-1
  \qquad\text{for every cyclic }1\ne C\le P.
\end{aligned}
$$

[Conditions in §7.3, printed p. 13](https://arxiv.org/pdf/2611.27642v1#page=13) ·
[Bibliographic record](../Library/FiniteGroups/mannamandal2026primeindex.md)

## Motivation

Theorem 7.6 derives the two necessary inequalities by deleting a single
cyclic-subgroup fibre in one Sylow coordinate of the quotient graph.
Deleting the union of the zero-coordinate sets for two Sylow factors
tests a constraint on their joint contribution to Hamiltonicity.
[Theorem 7.6, printed p. 14](https://arxiv.org/pdf/2611.27642v1#page=14)

## Gap

Theorem 7.7 allows one potentially noncyclic Sylow factor. It states that if
$P\ne 1$ is a $p$-group for an odd prime $p$ and $R$ is cyclic of odd order
prime to $p$, allowing $R=1$, then $\Gamma(P\times R\times C_2)$ is
Hamiltonian exactly when $N_p(P)\le 2|R|$ and
$c_P(C)\le 2\varphi(|C|)|R|-1$ for every cyclic $1\ne C\le P$. In the
witness below the two Sylow factors are both noncyclic. [Theorem 7.7, printed p. 14](https://arxiv.org/pdf/2611.27642v1#page=14)

## Route

Take $K=C_3^4\times C_5^2$, which is nilpotent because it is abelian and
has odd order $81\cdot 25=2025>1$. Put $G=K\times C_2$ and write a vertex as
$(x,y,z)$ with $x\in\mathbb F_3^4$, $y\in\mathbb F_5^2$ and $z\in\mathbb F_2$.
The Sylow factors are the two vector spaces under addition. Their
subgroups of order $3$ and $5$, respectively, are lines. Each nonzero
vector belongs to a unique line with $p-1$ nonzero vectors. Hence H1 reads

$$
N_3(C_3^4)=\frac{3^4-1}{3-1}=40\le 2\cdot25=50,\qquad
N_5(C_5^2)=\frac{5^2-1}{5-1}=6\le 2\cdot81=162.
$$

Every nontrivial cyclic subgroup of either Sylow group has order $p$, so
each has zero cyclic children. For $p=3,5$ respectively, the H2 bounds
are $2(3-1)25-1=99$ and $2(5-1)81-1=647$.

Delete the set $D=\{(x,y,z):x=0\text{ or }y=0\}$. Its size is
$2(25+81-1)=210$. At a surviving vertex, write $L_3(x)=\mathbb F_3x$ and
$L_5(y)=\mathbb F_5y$. The cyclic subgroup it generates is
$L_3(x)\times L_5(y)\times\langle z\rangle$. Indeed, any prescribed
multiples in the individual coordinates are obtained by a common
integer multiple by the Chinese remainder theorem for $3,5,2$.
Containment between two surviving cyclic subgroups projects to
containment of lines in each factor. These lines have equal orders in
their respective factors, so both line labels agree.

Within a fixed line pair, the $z=0$ and $z=1$ subgroups have orders $15$
and $30$. The former is contained in the latter with prime index $2$.
Thus every vertex of one layer is adjacent to every vertex of the
other, and all vertices within one layer generate the same subgroup.
The two vectors can each change by a nonzero scalar across an edge.
Each layer has $(3-1)(5-1)=8$ vertices. All $40\cdot6=240$ line pairs are
realized, and each gives a connected $K_{8,8}$ with no edges to another
pair. The induced graph on $G\setminus D$ therefore has exactly 240
components.

Deleting 210 vertices from a Hamiltonian cycle leaves at most 210
nonempty runs, since each run starts just after a deleted vertex in the
cyclic order. Every surviving vertex belongs to a run, and every run
lies in one component of the induced graph. Since $240>210$, no
Hamiltonian cycle exists.

## Falsifier

The finite witness has $|G|=4050$, a cut of size 210, and 240 surviving
components of size 16. To reproduce it directly from Definition 1.1,
enumerate all triples above, group them by their cyclic subgroups obtained
by repeated addition, and join the groups of generators across strict
containments of index $2$, $3$, or $5$. Delete $D$ and count connected
components. This enumeration gives 574 cyclic subgroups, 38,865 edges
before deletion, and 3,840 survivors, each of degree 8 in the induced
graph. The argument in Route derives the same obstruction without
enumerating edges.

## Evidence

### Comparison with the paper

| Location | Relation to the witness |
| --- | --- |
| Definition 1.1 and §2.4 | Vertices are group elements. Each cyclic subgroup contributes the independent class of its generators. |
| Lemmas 2.11 and 2.12 | The quotient of each elementary abelian Sylow factor is a star on its zero subgroup and its lines. The quotient for $G$ is their Cartesian product with an edge. |
| Lemma 7.4(ii) | The component bound applies to the union of the two zero-coordinate sets in the quotient, of total weight 210. The element graph left by that deletion has 240 connected components. [Printed p. 13](https://arxiv.org/pdf/2611.27642v1#page=13) |
| Theorems 7.6 and 7.7 | The witness satisfies both necessary conditions and has two noncyclic Sylow factors. The sufficiency theorem assumes a cyclic complement. |
| Corollary 7.8(iii) and Theorem 7.9(iii) | The former's proof gives H1 implying H2 for abelian Sylow factors. The latter proves path–cycle equivalence in the abelian $p$-group and cyclic-complement setting of that corollary. |

For odd-order $K$, the edges joining $(x,0)$ to $(x,1)$ form a perfect
matching. The generated subgroups are $\langle x\rangle\times 1$ and
$\langle x\rangle\times C_2$, of relative index $2$. These edges pair the
two bipartition classes, so the balance condition of Lemma 7.4(i) holds.
Each of the two layers contains a copy of the connected graph
$\Gamma(K)$. If $|K|>1$, the layer edges and the matching form a
connected spanning subgraph that stays connected after deleting any
one vertex or any one edge. For a deleted vertex, the intact layer
connects the remaining vertices through the matching. Every layer
edge lies on a square with its copy in the other layer and two
matching edges, and every matching edge lies on such a square.
The single-coordinate cuts of Theorem 7.6 give H1 and H2, both of which
hold for the witness. Lemma 7.4(ii) gives a direct paper proof once the
two-coordinate cut and its surviving components have been identified.
[Lemmas 2.5 and 2.6](https://arxiv.org/pdf/2611.27642v1#page=3) ·
[Lemma 7.4](https://arxiv.org/pdf/2611.27642v1#page=13) ·
[Theorem 7.6](https://arxiv.org/pdf/2611.27642v1#page=14)

### Two-factor obstruction

For finite $p$- and $q$-groups $P,Q$ and any finite group $R$, consider
$\Gamma(P\times Q\times R)$. The primes $p,q$ may coincide. Delete vertices
whose $P$-coordinate or $Q$-coordinate is the identity. Each remaining
vertex is labelled by the unique order-$p$ and order-$q$ subgroups of
its two cyclic projections. An edge gives containment of the cyclic
projections, preserving these labels, and every label pair occurs by
choosing generators and taking the identity in $R$. If the graph is
Hamiltonian, the same run count gives
$N_p(P)N_q(Q)\le |R|(|P|+|Q|-1)$.

The private Lean lemma `MannaMandal.product_cut_bound` proves this
inequality. `MannaMandal.result : ¬ MannaMandal.claim` applies it to
$P=C_3^4$, $Q=C_5^2$ and $R=C_2$, where Hamiltonicity would require
$240\le210$. Lean uses the 240 surviving labels, which already suffice
for the contradiction. The exact $K_{8,8}$ decomposition is derived in
Route. Direct compilation against pinned Mathlib reports exactly
`propext`, `Classical.choice`, and `Quot.sound` as the axiom dependencies
of both declarations.
[Lean source](../D5/S3/FiniteGroups/StructureGraphs/PrimeIndexHamiltonicityRefutation.lean) ·
[Two-factor target](https://github.com/the-omega-institute/trureturing/issues/36851)

## Triage

The example in Route answers the first question even with $|K|>1$. A
separate refutation answers the second question with an odd-order
nilpotent group satisfying H1 and violating H2.
[H1-to-H2 refutation](https://github.com/the-omega-institute/trureturing/blob/f1507eb200ffa3f93da681fd6c3e821e4dc9a064/D5/S3/FiniteGroups/StructureGraphs/MannaMandalSylowBoundsRefutation.lean#L558-L560)

For the third question the two-vertex path already gives a negative
answer if $K=1$ is allowed. The cut also rules out a Hamiltonian path
for the witness in Route, since deleting 210 vertices from a path
gives at most 211 runs. The implication for general nontrivial $K$
is outside this settlement.

## ASSUMED-UNVERIFIED

The bounded literature check found no later settlement of the first
question in the results examined. The arXiv phrase and identifier
searches each returned zero records for 21 November through 1 December
2026. Publication priority and coverage beyond the sources examined
remain unverified.
[arXiv version record](https://arxiv.org/abs/2611.27642v1) ·
[arXiv search query](https://export.arxiv.org/api/query?search_query=%28all%3A%22prime%20index%20elements%20graph%22%20OR%20all%3A%222611.27642%22%29%20AND%20submittedDate%3A%5B202611210000%20TO%20202612012359%5D)
