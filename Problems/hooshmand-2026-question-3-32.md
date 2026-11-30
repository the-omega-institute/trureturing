---
slug: hooshmand-2026-question-3-32
bibkey: hooshmand2026infinitesubfactors
doi: 10.48550/arXiv.2604.08724
url: https://arxiv.org/abs/2604.08724v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/HooshmandQuestion332.result
---

# Hooshmand Question 3.32 on stable subindices of open real sets

## Problem

Hooshmand asks in §3.2, Question 3.32, “Does for every cardinal number
1 ≤ k ≤ ℵ₀ there exist an unbounded uncountable subset containing
an interval with |ℝ : A| = k?” For each such cardinal, the witness
must have actual inclusion-maximal subsets $B$ for which addition on
$A\times B$ is injective, and all these subsets must have cardinality
$k$. Commutativity identifies the left and right subfactors, and their
common, attained cardinality is the stable subindex.
[Question 3.32, p. 25](https://arxiv.org/pdf/2604.08724v1#page=25).

对每个满足 $1\le k\le\aleph_0$ 的基数，求实数集 $A$，使其无界、
不可数且含非退化区间。使 $A\times B$ 上的加法为单射的包含极大子集
$B$ 必须存在，且所有此类 $B$ 的基数均为 $k$。加法交换性使左右子因子
相同，因此左右上下子指标均为 $k$。本证明给出开且向上无界的 $A$。

## Motivation

The question imposes a geometric condition on realizability of stable
subindices. The interval condition allows a common positive separation
bound on compatible choices. The unboundedness condition requires
constructions that preserve the exact packing cardinality over the
whole real line.

## Gap

The tier-one preregistration checked the original v1 paper, including
Proposition 2.3 and Theorem 3.33, which supply finite-index constructions
without the interval condition. The bounded literature search reported
no exact resolution of Question 3.32 in the two citing works
arXiv:2607.08805v2 and arXiv:2610.39463v1. The paper's criterion for direct
products and its definition of inclusion-maximal subfactors are used
literally. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/36383),
[Hooshmand's paper](https://arxiv.org/abs/2604.08724v1),
[citing work](https://arxiv.org/abs/2607.08805v2),
[citing work](https://arxiv.org/abs/2610.39463v1).

## Route

For a positive natural number $n$, let
$F_n=\{z\in\mathbb Z:-n<z<n,\ z\ne0\}$, viewed as a subset of $\mathbb R$.
Enumerate rational pairs $(q_j,r_j)$ with $0<r_j<1/4$ and
$(q_j-r_j,q_j+r_j)\subseteq\mathbb R\setminus F_n$. These intervals cover
the complement by openness and rational density. In each stage put two
open intervals of width $r_j$ with displacement $q_j$. Place successive
stages above their predecessors with gap exceeding $n$. Differences
within a stage avoid $F_n$ by the radius bound and the enumerated interval
condition. Differences between stages avoid $F_n$ by the separation.
For any $d=q_j+s$ with $|s|<r_j$, offsets $(r_j+s)/2$ and $(r_j-s)/2$
in the two intervals realize the difference $d$. Consequently
$A-A=\mathbb R\setminus F_n$.

Every maximal direct subset $B$ is nonempty and all its nonzero pairwise
differences belong to $F_n$. Fixing one member makes $B$ finite. If $b$
is its minimum, every member of $B$ lies in $b+\{0,\ldots,n-1\}$.
That full block is direct, so maximality gives equality and cardinality
$n$. This includes $n=1$.

For the countably infinite index, put
$A=\bigcup_{j\ge0}(4^j,4^j+1/4)$.
Differences of distinct compatible choices have absolute value at least
$1/4$, so the map $b\mapsto\lfloor4b\rfloor$ is injective into
$\mathbb Z$. For each $m\ge0$, the difference set misses
$(4^m+1/4,3\cdot4^m-1/4)$. If $B$ is finite, choose $m$ with
$4^m>|b|+1/4$ for every $b\in B$. The new choice $2\cdot4^m$ has
difference from each existing point in this gap, so $B$ extends strictly.
Every maximal direct subset is therefore countably infinite.

The union of a chain of direct subsets is direct, so Zorn's lemma supplies
a maximal subset in both branches. The two witnesses are open, unbounded
above, and each contains a nondegenerate open interval. Such an interval
is uncountable.

## Falsifier

A missed allowed finite difference, an occurrence of a forbidden
difference, a violation of the power-of-four gap or separation bounds,
or a maximal set of the wrong cardinality would falsify the construction.
Failure of maximal-set existence or of any geometric clause would
invalidate the quantified conclusion.

## Evidence

The kernel-checked theorem
`D5/S3/Arith/Additive/HooshmandQuestion332.result` quantifies over the
whole cardinal interval $1\le k\le\aleph_0$ and proves all the geometric,
existence and universal cardinality conditions.
[Lean result](../D5/S3/Arith/Additive/HooshmandQuestion332.lean),
[Blueprint](../Blueprint/D5/S3/Arith/Additive/HooshmandQuestion332.md),
[frozen module](../Golden/Frozen/state/D5/S3/Arith/Additive/HooshmandQuestion332.lean.json),
[Reg](../Reg/D5/S3/Arith/Additive/HooshmandQuestion332.lean).

## Triage

### What the settlement shows

- **Proved.** Every positive finite stable subindex is realized by an
  unbounded open real set containing an interval. The decisive property
  is the exact difference-set complement $F_n$.
- **Proved.** The stable subindex $\aleph_0$ is realized by an unbounded
  open real set containing an interval. The decisive properties are a
  positive separation bound and gaps wide enough to extend every finite
  compatible subset.
- **Proved.** Each witness admits an actual maximal direct subset, and
  every maximal subset has the requested cardinality. The result
  settles Question 3.32 affirmatively, with the strengthened geometric
  conclusion that the witness is open and unbounded above.
- **Open.** Classification of all real subsets with each stable subindex
  and any further geometric restrictions beyond the proved construction
  are outside the conclusion.

## ASSUMED-UNVERIFIED

Literature priority beyond the checked sources remains unverified.
