---
slug: hooshmand-2026-problem-2-14a
bibkey: hooshmand2026infinitesubfactors
doi: 10.48550/arXiv.2604.08724
url: https://arxiv.org/abs/2604.08724v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/HooshmandProblem214a.result
---

# Hooshmand Problem 2.14(a) on universal infinite maximal runs

## Problem

Does an infinite group $G$ have a subset $A$ for which every right
subfactor algorithm run is infinite and maximal? Write $D=A^{-1}A$.
The first choice is arbitrary, and each later $g_j$ avoids every $Dg_i$
with $i<j$. A finite run ends at its first covering index $N\geq0$ and
has $N+1$ choices. An infinite run is maximal exactly when the right
translates over all natural indices cover $G$.
[Problem 2.14(a)](https://arxiv.org/html/2604.08724v1#S2.I8.i1),
[§2.2](https://arxiv.org/html/2604.08724v1#S2.SS2).

是否存在无限群 $G$ 及其子集 $A$，使其每次右子因子算法运行都无限且极大？
令 $D=A^{-1}A$。第一项可任取，其后每个 $g_j$ 避开所有 $i<j$ 的右平移
$Dg_i$。有限运行在这些右平移首次覆盖 $G$ 的指标 $N\geq0$ 处停止，
共有 $N+1$ 项。当全部自然数指标对应的右平移覆盖 $G$ 时，无限运行是极大的。
[问题 2.14(a)](https://arxiv.org/html/2604.08724v1#S2.I8.i1)、
[第 2.2 节](https://arxiv.org/html/2604.08724v1#S2.SS2)。

## Motivation

The problem asks whether every sequence of legal choices can be forced
both to continue indefinitely and eventually to cover the group in the
union over all choices.

## Gap

Example 2.11 shows that a maximal infinite run and a nonmaximal infinite
run can coexist. The missing step for Problem 2.14(a) was to produce a
violating run for every infinite group and every subset. The bounded
preregistration and independent review found no exact settlement among
the checked literature and repository declarations. Frozen Problem
2.14(b) supplies the three run predicates used here and settles its own
mixed-length existence question.
[Example 2.11](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition11),
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/36394#issuecomment-7279227267),
[Problem 2.14(b)](hooshmand-2026-problem-2-14b.md).

## Route

If there is a legal covering finite history, its next choice after each
proper prefix witnesses the gap in that prefix. Thus it is a run
ending at first coverage. Otherwise choose an uncovered point after each
legal finite prefix, obtaining a coherent sequence of histories. For
nonempty $A$, $1\in D$ forces distinct choices. Its tail retains legality
and omits its original head $g_0$. If $g_0=d g_j$ with $d\in D$ and
$j>0$, inversion symmetry gives $g_j=d^{-1}g_0\in Dg_0$, contrary to
legality. The next choice of the tail witnesses every finite-prefix
gap. When $A$ is empty, all translates are empty and an embedding
$\mathbb{N}\hookrightarrow G$ gives an injective infinite run.

## Falsifier

An infinite group and a subset with no first-covering finite run and
full coverage for every legal injective infinite run with finite-prefix
gaps would falsify the witness disjunction. The theorem supplies a run
that contradicts one of those two conditions for every such pair.

## Evidence

The theorem `D5/S3/Arith/Additive/HooshmandProblem214a.result` gives the
witness disjunction at each type universe, for all infinite groups and
all subsets, including the empty set. A separate scratch check applies
the disjunction to the expanded literal negation of the source
existence question.
[Lean source](../D5/S3/Arith/Additive/HooshmandProblem214a.lean),
[Blueprint](../Blueprint/D5/S3/Arith/Additive/HooshmandProblem214a.md),
[Candidate and evidence](https://github.com/the-omega-institute/trureturing/issues/36394).

## Triage

### What the settlement shows

- **Refuted.** `D5/S3/Arith/Additive/HooshmandProblem214a.result` excludes
  the proposed pair. If all runs are infinite, extending finite prefixes
  and dropping the first choice produces an infinite run with a gap in
  the full union.
- **Source example.** Theorem 2.12(f) uses the weaker condition that
  every run is infinite and at least one is maximal. For
  $A=\{0,1\}\subseteq\mathbb{Z}$ the difference set is
  $\{-1,0,1\}$. A finite union of its translates is finite. The run
  $g_n=2n$ misses all integers below $-1$, and enumerating all even
  integers gives a maximal run. Both runs are legal because distinct
  even choices differ by at least $2$ in absolute value.
  [Theorem 2.12(f)](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition12),
  [Example 2.11](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition11).
- **Consequence of the same result.** The premise of Question 2.15 is
  impossible, so it gives no case in which to evaluate the subindices.
  The statement in Theorem 2.12(f) about the existence of some maximal
  run still has instances.
  [Question 2.15](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition15).

## ASSUMED-UNVERIFIED

Literature priority beyond the checked sources, including the full text
of the 2020 predecessor, remains unverified.
[2020 predecessor](https://doi.org/10.1142/S0219498820501017).
