---
slug: isgur-kuznetsov-tanny-2012-conjecture-3-2
bibkey: isgur2012nestedceiling
doi: 10.48550/arXiv.1204.6714
url: https://arxiv.org/pdf/1204.6714v1#page=8
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.conjecture_3_2
---

# Isgur–Kuznetsov–Tanny Conjecture 3.2

## Problem

Let $q\ge2$ be an integer, let $C(n)=\lceil n/q\rceil$, and let the
shifts $s_i$ be integers and the lags $a_{ij}$ positive integers. The
hypothesis is that $C$ satisfies equation (1.1) with $k=q$, every
$p_i=q-1$, and $\nu=0$:

$$
C(n)=\sum_{i=1}^{q} C\left(n-s_i-\sum_{j=1}^{q-1}C(n-a_{ij})\right).
$$

Conjecture 3.2 asserts that $q\nmid a_{ij}$ for every $i,j$ and
$q\sum_{i=1}^q s_i=\sum_{i=1}^q\sum_{j=1}^{q-1}a_{ij}$.
[Conjecture 3.2](https://arxiv.org/pdf/1204.6714v1#page=8) · [Literature note](../Library/RecurrenceAlgebraic/isgur2012nestedceiling.md) · [#37274](https://github.com/the-omega-institute/trureturing/issues/37274)

### Statement echo

| Source clause | Lean interpretation |
| --- | --- |
| $q$ outer terms, $q-1$ inner terms in each branch, $\nu=0$ | The two sums range over `Fin q` and `Fin (q - 1)`. The recurrence equality has no additive constant. The hypothesis is `2 ≤ q`, as required by the positive branch order. |
| $\lceil n/q\rceil$ solves the recurrence | For some integer threshold `N`, the equality obtained by substituting `ceilDiv q` holds for every integer `n ≥ N`. Formal satisfaction and generation of this sequence both supply that eventual identity. |
| Integer shifts and positive integer lags | Both tables take values in `ℤ`. Positive lags are included by specialization. |
| No lag is divisible by $q$ | The conclusion is `∀ i j, ¬ (q : ℤ) ∣ a i j`. |
| The shift balance | The theorem gives `(q : ℤ) * (∑ i, s i) = ∑ i, ∑ j, a i j` in the integers. |
| Strengthened residue conclusion | For each integer residue `0 ≤ r` and `r < q`, count pairs in `Fin q × Fin (q - 1)` with lag remainder `r`. The count is zero at zero and `q` at every nonzero residue. |

## Motivation

The paper constructs a family of homogeneous recursions solved by the
same ceiling sequence. The conjecture asks which arithmetic constraints
every recursion of the specified branch counts must obey.

## Gap

The explicit family in Theorem 3.1 gives examples. Conjecture 3.2
requires necessity for arbitrary shifts and lags whose recurrence
has the ceiling solution.
[Theorem 3.1 and Conjecture 3.2](https://arxiv.org/pdf/1204.6714v1#page=8)

## Route

Write $a_{ij}=qb_{ij}+t_{ij}$ with $0\le t_{ij}<q$ and put
$c_i=s_i-\sum_j b_{ij}$. At $n=qm+r$ the inner ceiling is
$m-b_{ij}+\mathbf 1_{t_{ij}<r}$. For fixed $r$, summing the reduced
identity over $m=qM+h$ for $0\le h<q$ uses
$\sum_{h=0}^{q-1}C(h+x)=x+q-1$. Choose $M$ so the whole period lies
in the substitution tail.

If $U(r)$ is the number of lag remainders less than $r$, the period sums
at $r=0$ and at $1\le r\le q$ give, respectively,
$\sum_i c_i=\sum_{h=0}^{q-1}h$ and $U(r)=q(r-1)$. Consecutive
differences give the exact global residue counts, including the largest
remainder $q-1$ using the endpoint $r=q$. In the sum of $U(r)$ over
$1\le r\le q$, a lag of remainder $t$ contributes $q-t$. This
recovers the sum of the remainders and hence the shift balance.

## Falsifier

A parameter choice with a tail identity and a divisible lag, a failed
shift balance, or a nonzero residue of multiplicity other than $q$ would
contradict the corresponding clause. The period sum applies separately
at every input residue, including the two endpoints used for consecutive
differences.

## Evidence

`conjecture_3_2` gives both conclusions of the printed conjecture and
the global residue counts. The proof uses Mathlib's period sum for
integer Euclidean division. Its live mathematical step converts the
family of tail equalities into the exact threshold counts $U(r)$.
[Lean source](../D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.lean)

## Triage

The theorem covers all positive orders in the conjecture and extends its
necessary conditions to arbitrary integer lags under eventual substitution.
The residue counts concern the whole lag array.

The paragraph immediately following Conjecture 3.2 invokes Theorem
2.2(ii) to normalize the additive constant $\nu$ in equation (1.1) to
zero. For an integer $\nu$, replace $s_1$ by $s'_1=s_1-q\nu$ and
leave the other shifts and all lags fixed. Since
$C(x+q\nu)=C(x)+\nu$, the first outer term absorbs the additive
constant, giving the homogeneous tail identity at the same threshold.
The compiled Lean theorem `conjecture_3_2` proves the homogeneous
case. Applying it to the normalized parameters gives the same
nondivisibility and global residue counts for the original lags, and
$q(\sum_i s_i-q\nu)=\sum_{i,j}a_{ij}$. Thus the original parameters
satisfy

$$
q\sum_i s_i=\sum_{i,j}a_{ij}+q^2\nu.
$$

This extension to arbitrary integer $\nu$ is a paper derivation from
the compiled homogeneous theorem.
[Theorem 2.2(ii)](https://arxiv.org/pdf/1204.6714v1#page=4) · [Conjecture 3.2 and following paragraph](https://arxiv.org/pdf/1204.6714v1#page=8)

## ASSUMED-UNVERIFIED

The related theorems audited here cover the two-branch case. The
preregistered search and supplied texts yielded no proof of the full
arbitrary-$q$ statement. Literature priority beyond that search remains
open.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/37274) · [Theorem 3.1](https://arxiv.org/abs/1107.3852) · [Theorem 5.2](https://arxiv.org/abs/1509.02613)
