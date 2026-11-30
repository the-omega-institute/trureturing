---
slug: hooshmand-2026-problem-2-14c
bibkey: hooshmand2026infinitesubfactors
doi: 10.48550/arXiv.2604.08724
url: https://arxiv.org/abs/2604.08724v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/HooshmandProblem214b.result
---

# Hooshmand Problem 2.14(c) on full right subfactor algorithm spectra

## Problem

Problem 2.14(c) asks for the two RSFA number sets $\mathbb Z_{>0}$ and
$\mathbb Z_{>0}\cup\{\aleph_0\}$. For each $b\in\{\mathrm{false},\mathrm{true}\}$,
find a countably infinite abelian group $G$ and one nonempty $A\subseteq G$.
Write $D=A^{-1}A$. The first choice $g_0$ is arbitrary and for every $i<j$
a legal $g_j$ satisfies $g_j\notin Dg_i$. For each natural $N$, a finite run
with least covering index $N$ exists exactly when $N\geq1$. Such a run has
$N+1$ choices, covers $G$ by their right translates, and leaves an uncovered
point at every prefix ending before $N$. A legal run indexed by all of
$\mathbb N$ with a gap at every finite prefix exists exactly when $b$ is
true. In that branch there is an injective legal run with those gaps and
$\bigcup_{i\in\mathbb N}Dg_i=G$. The witnesses $G,A$ are shared across all
these clauses within each branch. [Problem 2.14(c)](https://arxiv.org/html/2604.08724v1#S2.I8.i3),
[§2.2](https://arxiv.org/html/2604.08724v1#S2.SS2),
[Library note](../Library/Semigroups/hooshmand2026infinitesubfactors.md).

对每个布尔值 $b$，取一个可数无限阿贝尔群 $G$ 及同一个非空子集
$A\subseteq G$，令 $D=A^{-1}A$。首项可任取，其后每项 $g_j$ 必须避开
所有 $i<j$ 的右平移 $Dg_i$。有限运行在最小覆盖指标 $N$ 处停止，
故恰取 $N+1$ 项，且每个更早的前缀均未覆盖。这样的 $N$ 恰为正整数。
定义在全体自然数上且每个有限前缀均未覆盖的合法运行存在，当且仅当
$b=\mathrm{true}$。此时有一个单射的合法无限运行，其全部右平移之并覆盖
$G$。每个分支内的各项要求使用同一个 $G$ 与同一个 $A$。
[问题 2.14(c)](https://arxiv.org/html/2604.08724v1#S2.I8.i3)，
[第 2.2 节](https://arxiv.org/html/2604.08724v1#S2.SS2)。

## Motivation

The finite stopping indices can be unbounded for a single subset. The
question asks whether the existence of an infinite run is independently
variable under that constraint. Problem 2.14(b) already gives one finite
and one infinite maximal run for a common subset.
[Frozen 2.14(b) proof](../D5/S3/Arith/Additive/HooshmandProblem214b.lean).

## Gap

Proposition 2.3 realizes the complement of an inversion-invariant forbidden
set omitting the identity under the strict bound $|F|<|G|$. Both models
here have $|F|=|G|=\aleph_0$, since each cyclic axis contributes a
distinct nonzero point. The last integer coordinate supplies the extra
avoidance condition. Hooshmand's Theorem 2.23 prescribes a right upper
subindex in its stated range. A supremum does not determine either the
attained finite lengths or the existence of an infinite run.
[Proposition 2.3](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition3),
[Theorem 2.23](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition23).

Kabenyuk relates direct sets to maximal cliques, realizes finite symmetric
forbidden sets, and proves instability by producing maximal right subsets
of unequal sizes. The two-element finite-group study uses a related
collision criterion on a different carrier. The bounded screen found no
equivalent exact settlement in those sources, the checked Lean libraries,
or the two pinned Mathesis catalogs. The five index files in each snapshot
were checked for the author, source identifier and related RSFA and
right-subfactor terms. [Kabenyuk](https://arxiv.org/html/2602.22876v1),
[Hooshmand and Kabenyuk](https://arxiv.org/html/2610.39463v1),
[Mathesis catalog 90aa8e1](https://github.com/mathesis-papers/catalog/tree/90aa8e10eee60f99a7c4f16935ad63a31c6d345c),
[Mathesis catalog 513585f](https://github.com/mathesis-papers/catalog/tree/513585fe17355bb2f1013aa3ca6f67f04eb8cd58),
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/36356#issuecomment-7277377635),
[§3.2 evidence](https://github.com/the-omega-institute/trureturing/issues/36356#issuecomment-7278044366).

## Route

Let $H$ be a countable abelian group and $D\subseteq H\times\mathbb Z$
contain zero, be closed under negation, and contain every point of nonzero
last coordinate. Enumerate $D$ as $(d_n)_{n\ge0}$, writing $t_n$ for the
last coordinate of $d_n$. Start with $s_0=0$ and put
$s_{n+1}=s_n+|t_n|+1$. At each $n$ place the pair $x_n,x_n+d_n$ where
$x_n=(0,s_n+\max(0,-t_n))$. Both heights belong to
$[s_n,s_n+|t_n|]$. Distinct blocks have disjoint height intervals, so
every cross-block difference belongs to $D$ by its nonzero height.
The within-block differences are $0,d_n,-d_n$. The union $A$ of the
blocks is nonempty and $A-A=D$, since the pair at index $n$ realizes
$d_n$. This is `D5/S3/Arith/Additive/HooshmandProblem214c.exists_nonempty_sub_self_eq`.

Use $H=(\bigoplus_{n\ge0}\mathbb Z/(n+2)\mathbb Z)\times\mathbb Z$
and $G=H\times\mathbb Z$ in additive coordinates. The finite-support
sum is countable and the last coordinate embeds $\mathbb Z$. Let $F_b$
be the nonzero points on each cyclic axis with all other coordinates
zero, together with the nonzero points of the first integer axis when
$b$ is true. Its complement satisfies the difference-set lemma. In the
multiplicative form of $G$, membership of $x$ in the right translate by
$g$ is equivalent to $x-g\in A-A$. Thus a pair of choices is legal in
order exactly when its later-minus-earlier difference lies in $F_b$.

Enumerate any entire allowed axis. The difference of two distinct
points on it is forbidden, so every choice is legal and every later
point gives a gap at all prefixes preceding it. To cover $x$, use
choice zero if $x\notin F_b$. If $x$ is on the chosen axis, use choice
$x$. For forbidden $x$ on a different axis, subtract any nonzero
choice on the chosen axis. Two nonzero coordinates put that difference
outside $F_b$. Hence the full axis covers. For $N\ge1$ the cyclic axis
at $n=N-1$ has exactly $N+1$ choices, and index zero is impossible
because adding a fixed nonzero order-two axis point to any sole choice
gives an uncovered point.

In the false branch, subtract the first choice from every choice. All
nonzero differences lie on allowed finite axes. The second difference
fixes the axis, since a later difference on a distinct axis yields
a mixed difference between those two choices. Greediness also forces
distinct choices because $0\notin F_b$. An infinite sequence would
therefore inject $\mathbb N$ into a finite axis. In the true branch
a bijection from $\mathbb N$ to the first integer axis gives the
greedy infinite run with finite-prefix gaps and full cover.

## Falsifier

For either witness, a run at index zero or the failure of the axis of
order $N+1$ to attain any positive $N$ would invalidate the finite
spectrum. A legal sequence indexed by all natural numbers would
invalidate the false branch. The true branch requires an injective,
greedy enumeration with no covering finite prefix and with a cover
by its full range. The difference equality, mixed-coordinate test and
axis covering argument address these obligations.

## Evidence

The scoped mathematical endpoint is `D5/S3/Arith/Additive/HooshmandProblem214c.result`.
It uses the difference-set theorem in the same module and the frozen
`Greedy`, `FiniteRSFA` and `InfiniteMaximalRSFA` predicates from 2.14(b).
The expanded exact-statement check and kernel replay passed for the merged
module with its pinned imports loaded. Both public theorems use
`propext`, `Classical.choice` and `Quot.sound`.
[Lean source](../D5/S3/Arith/Additive/HooshmandProblem214c.lean),
[Scribe source](../Blueprint/D5/S3/Arith/Additive/HooshmandProblem214c.scribe.cs),
[Public proof evidence](https://github.com/the-omega-institute/trureturing/issues/36356#issuecomment-7277831426).

## Triage

**Proved.** Both spectra are realized by countably infinite abelian models.
The sole typed settlement is `D5/S3/Arith/Additive/HooshmandProblem214c.result`.

### What the settlement shows

- **Proved in the settlement.** The finite spectrum attains every positive
  stopping index in each branch. Separated heights realize the exact
  difference set, while the allowed axes determine the run lengths. The
  finite lengths have no finite upper bound even in the branch with no
  legal infinite run. The first integer axis gives a covering infinite
  run in the other branch while preserving the finite spectrum.
  [Settlement theorem](../D5/S3/Arith/Additive/HooshmandProblem214c.lean).
- **Deduction using the source correspondence.** By Lemma 2.9 and Theorem
  2.12(a–b), all maximal right subfactors in these countable models come
  from maximal runs. The finite cardinalities are exactly $2,3,\ldots$
  because $N$ is the covering index. The lower right subindex is $2$
  and the upper right subindex is $\aleph_0$ in both branches. The
  upper value is attained precisely in the true branch. This is a
  consequence of the settlement and the source correspondence.
  [Lemma 2.9](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition9),
  [Theorem 2.12](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition12).
- **Source boundaries.** The true branch also meets the stronger
  existence clause of 2.14(b), whose frozen proof supplies the predicates
  used here. Both witnesses have finite runs, so neither satisfies the
  all-runs-infinite hypothesis in 2.14(a) and Question 2.15. The
  source's zero-index exclusion follows directly from the definitions.
  If one right translate covers, then $A^{-1}A=G$ and all first choices
  already cover. These are deductions from the predicates and the
  cited source within this dossier.
  [Problem 2.14](https://arxiv.org/html/2604.08724v1#S2.I8),
  [§2.2 and Question 2.15](https://arxiv.org/html/2604.08724v1#S2.SS2).

In v1, Corollary 2.13(b) assigns RSFA number $1$ when $\mathcal C(A)=\varnothing$.
Then $D=A^{-1}A=G$, so $Dg_0=G$ for every first choice. The definition in §2.2
and the proof of Lemma 2.9 give this one-choice run index $N=0$. Problem
2.14(c) excludes a spectrum containing $0$ and all positive integers. The
settlement uses the least covering index defined in §2.2.<br>
v1 的推论 2.13(b) 在 $\mathcal C(A)=\varnothing$ 时将 RSFA 数写为 $1$。
此时 $D=A^{-1}A=G$，任取首项 $g_0$ 都有 $Dg_0=G$。第 2.2 节的定义和
引理 2.9 的证明均给出单项运行的指标 $N=0$。问题 2.14(c) 排除同时包含
$0$ 和所有正整数的谱。本证明采用第 2.2 节定义的最小覆盖指标。
[Corollary 2.13(b)](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition13),
[§2.2](https://arxiv.org/html/2604.08724v1#S2.SS2),
[Lemma 2.9](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition9),
[Problem 2.14(c)](https://arxiv.org/html/2604.08724v1#S2.I8.i3).

## ASSUMED-UNVERIFIED

Literature priority beyond the bounded screen remains unverified. The
source-derived right-subindex consequences are deductions in this
dossier without a separate Lean declaration.
