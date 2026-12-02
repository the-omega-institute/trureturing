---
slug: hooshmand-2026-g1-refutation
bibkey: hooshmand2026infinitesubfactors
doi: 10.48550/arXiv.2604.08724
url: https://arxiv.org/abs/2604.08724v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/HooshmandG1Refutation.result
---

# Hooshmand §1.4(g1) on finite left difference length

## Problem

Let $G$ be a group and $A\subseteq G$. Define $D_0=A$,
$D_{n+1}=D_n^{-1}D_n$, and $D_\infty=\bigcup_{n\ge1}D_n$. The left
difference length is the least $N\in\mathbb N$ with $D_N=D_{N+1}$ if such
an $N$ exists, and is infinite otherwise. A right subfactor is an
inclusion-maximal subset $B$ for which multiplication on $A\times B$
is injective. Write $S=\{|B|: B\text{ is a right subfactor}\}$. The
upper and lower right subindices are $\sup S$ and $\inf S$, respectively.
Question (g1), under the parent question (g), asks whether for every such
$G,A$ with $D_\infty=G$ and finite left difference length, $\sup S$ or
$\inf S$ must be finite. Exhaustiveness forces $A$ to be nonempty because
the iterates of the empty set are empty and $G$ has an identity.
[arXiv v1 §1](https://arxiv.org/html/2604.08724v1#S1),
[§1.1](https://arxiv.org/html/2604.08724v1#S1.SS1),
[§1.2](https://arxiv.org/html/2604.08724v1#S1.SS2),
[§1.4(g1)](https://arxiv.org/html/2604.08724v1#S1.SS4.p2).

设 $G$ 为群，$A\subseteq G$。令 $D_0=A$、
$D_{n+1}=D_n^{-1}D_n$，以及 $D_\infty=\bigcup_{n\ge1}D_n$。
左差长度是使 $D_N=D_{N+1}$ 的最小非负整数 $N$，若这样的 $N$
不存在，则长度为无穷。右子因子是使 $A\times B$ 上的乘法映射为单射的
包含极大子集 $B$。设 $S=\{|B|:B\text{ 是右子因子}\}$，则右上、右下
子指标分别为 $\sup S$、$\inf S$。在母问题 (g) 的前提下，(g1) 问的是
对任意这样的 $G,A$，若 $D_\infty=G$ 且左差长度有限，则 $\sup S$ 或
$\inf S$ 是否必有一个有限。空集的各次迭代均为空，而群含单位元，故
$D_\infty=G$ 蕴含 $A$ 非空。
[arXiv v1 第 1 节](https://arxiv.org/html/2604.08724v1#S1)，
[第 1.1 节](https://arxiv.org/html/2604.08724v1#S1.SS1)，
[第 1.2 节](https://arxiv.org/html/2604.08724v1#S1.SS2)，
[第 1.4 节 (g1)](https://arxiv.org/html/2604.08724v1#S1.SS4.p2)。

The definitions and question use the same source identity as Problem 2.14(b).
[Shared Library note](../Library/Semigroups/hooshmand2026infinitesubfactors.md).

## Motivation

The question asks whether reaching the entire group after finitely many
left differences forces some right subfactor cardinality bound to be finite.

## Gap

The bounded literature screen queried the paper identifier and author,
the named question, finite left difference length with infinite right
subindices, and related factorization and difference-set terminology.
It found no independent settlement of the combined implication in the
checked sources. The bounded Mathesis catalog screen found no match in
either snapshot. The first had 258 works, 1,651 nodes, 258 repository
mappings, 247 archive entries, and 249 discovery entries. The second
had 260 works, 1,661 nodes, 260 repository mappings, 249 archive
entries, and 251 discovery entries. Related Hooshmand work studies
index stability, finite cyclic groups, and two-element subsets.
[Preregistration #36244](https://github.com/the-omega-institute/trureturing/issues/36244),
[Mathesis catalog at e382993fb3866c409ee11e092630b5a91bcdce02](https://github.com/mathesis-papers/catalog/tree/e382993fb3866c409ee11e092630b5a91bcdce02),
[Mathesis catalog at 513585fe17355bb2f1013aa3ca6f67f04eb8cd58](https://github.com/mathesis-papers/catalog/tree/513585fe17355bb2f1013aa3ca6f67f04eb8cd58),
[index stability](https://arxiv.org/html/2310.03438),
[finite cyclic groups](https://arxiv.org/html/2607.08805v2),
[two-element subsets](https://arxiv.org/html/2610.39463v1).

Quadratic planar functions and their relative difference-set geometry
are established. Graph differences at a nonzero horizontal displacement
range bijectively over the vertical coordinate, and the graph meets each
coset of the vertical subgroup once. The settlement here combines this
geometry with the least left-difference stabilization index and the
cardinalities of every maximal right subfactor in Hooshmand's exact
question. [Knarr and Stroppel, *Polarities of shift planes* (2009), §§1.7, 1.11, 1.13](https://doi.org/10.1515/ADVGEOM.2009.028).

## Route

Work additively in $G=\mathbb Q\times\mathbb Q$ and take
$A=\{(t,t^2):t\in\mathbb Q\}$, which contains $(0,0)$. A left
difference of horizontal displacement $d$ has vertical displacement
$(t+d)^2-t^2=2dt+d^2$. For $d\ne0$ and arbitrary $e\in\mathbb Q$,
take $t=(e-d^2)/(2d)$. For $d=0$ the only displacement is zero.
Thus $D_1=\{(d,e)\in G:d\ne0\}\cup\{(0,0)\}$. The Lean proof
uses the translated-square criterion in Problem 2.14(b).
[Donor theorem](../D5/S3/Arith/Additive/HooshmandProblem214b.lean).

For each $(d,e)\in G$, choose $r\in\{1,2\}$ with $d+r\ne0$.
Both $(r,0)$ and $(d+r,e)$ lie in $D_1$ and their difference
$(d+r,e)-(r,0)$ is $(d,e)$. Hence $D_2=G$. All iterates
from index $2$ onward are $G$ because $G-G=G$. The point $(1,0)$
lies in $D_1\setminus D_0$, and $(0,1)$ lies in $D_2\setminus D_1$.
Therefore $D_\infty=G$ and the least stabilization index is exactly $2$.

For distinct $b,b'\in B$, a collision $a+b=a'+b'$ with
$a,a'\in A$ occurs exactly when $b'-b\in D_1$. By the formula for
$D_1$, this happens exactly when their first coordinates differ.
Cancellation handles the case $b=b'$. Thus a direct $B$ has all
its points on one vertical fiber whenever it is nonempty. The empty set
extends to the fiber over $0$. Each full fiber $\{r\}\times\mathbb Q$
is direct and any additional point collides with a point of the fiber.
Consequently the maximal right subfactors are exactly the full fibers.
Each has cardinality $\aleph_0$, and the fiber over $0$ attains this
cardinality. The actual spectrum is the nonempty singleton
$\{\aleph_0\}$, with infimum and supremum both equal to $\aleph_0$.

## Falsifier

A missing positive-iterate group element, an equality at index zero or
one, or a maximal right subfactor of any other cardinality would
invalidate the counterexample. The construction rules out all three.

## Evidence

The Lean declaration `D5/S3/Arith/Additive/HooshmandG1Refutation.result` proves the
negation of the closed implication. The witness uses `exhaustive`,
`least_stabilization`, `rightSubfactor_iff_fiber`, `spectrum_singleton`,
and `both_subindices`. [Lean result](../D5/S3/Arith/Additive/HooshmandG1Refutation.lean),
[Blueprint](../Blueprint/D5/S3/Arith/Additive/HooshmandG1Refutation.md),
[frozen module](../Golden/Frozen/state/D5/S3/Arith/Additive/HooshmandG1Refutation.lean.json),
[result evidence #36244](https://github.com/the-omega-institute/trureturing/issues/36244#issuecomment-7268098467).

## Triage

- **Proved.** The nonempty rational parabola exhausts the group under
  positive left iterates and has least stabilization index $2$.
- **Proved.** Every maximal right subfactor is a full vertical fiber.
  Both right subindices equal $\aleph_0$.
- **Refuted.** The single witness falsifies §1.4(g1).

### What the settlement shows

- **Certified mechanism.** The collision condition in Eq. (1) uses
  $D_1=A^{-1}A$. For the rational parabola, $D_1$ omits exactly the
  nonzero vertical elements. This allows direct right subsets to occupy
  an entire infinite vertical fiber, even though the next difference
  $D_2$ fills the plane. Finite iterated coverage therefore permits
  infinite packing. The certified refutation is
  `D5/S3/Arith/Additive/HooshmandG1Refutation.result`.
  [Hooshmand §1, Eq. (1)](https://arxiv.org/html/2604.08724v1#S1).
- **Elementary corollary.** If $D_\infty=G$ and the least stabilization
  index is at most $1$, every positive iterate equals $D_1$, so $D_1=G$.
  For a nonempty direct right subset $B$, Eq. (1) then gives
  $BB^{-1}=\{1\}$. Indeed, if $b,c\in B$ then $bc^{-1}=1$, hence $b=c$.
  Every singleton is direct by cancellation and satisfies the covering
  condition $D_1B=G$. A maximal direct right subset is thus a singleton,
  and the infimum and supremum in §1.2 both equal $1$. This bound follows
  from the source definitions and Eq. (1).
  [Hooshmand §1](https://arxiv.org/html/2604.08724v1#S1),
  [§1.2](https://arxiv.org/html/2604.08724v1#S1.SS2).
- **Consequences for (g2) and (g3).** The proof gives both right
  subindices equal to $\aleph_0$ in the countably infinite rational plane.
  Thus the common right index is $\aleph_0$ at length $2$, refuting the
  converse in (g2). The forward implication is a separate question.
  In (g3), the source's additional condition means $G=\langle A\rangle$
  and $A\cup\{1\}$ has left difference length $N$, where $N$ is the
  length of $A$. The parabola already contains the identity (zero
  additively). Its generated subgroup
  contains $D_2=G$, and adjoining the identity leaves its length at $2$.
  The added condition therefore still allows the counterexample to (g1).
  These consequences and the length-one bound are deductions in this
  dossier. The sole typed settlement is (g1).
  [Hooshmand §1](https://arxiv.org/html/2604.08724v1#S1),
  [§1.4(g)](https://arxiv.org/html/2604.08724v1#S1.SS4.p2).

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded screen remains unverified.
The full text of the older work with DOI
[10.1142/S0219498820501017](https://doi.org/10.1142/S0219498820501017)
was unavailable for verification.
