---
slug: barrese-elder-harris-simpson-fixed-content-strict-ascents
bibkey: barreseelderharrissimpson2026flatfubini
doi: 10.26493/2590-9770.1883.9e1
url: https://adam-journal.eu/index.php/ADAM/article/download/1883/1715
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/WordAscents
---

# Sharp fixed-content run counts with strict ascents

## Problem

Kenny Barrese, Jennifer Elder, Pamela E. Harris and Anthony Simpson ask in §6,
item (6) of *Enumerating flat Fubini rankings*:

> Determining strict upper and lower bounds for the number of runs in a flattened Fubini ranking with runs of ascents and having a given content.

Here the runs are maximal contiguous strictly increasing blocks, with strictly
increasing first entries. A tie at adjacent positions starts a new run, as at
the second junction of $(1,2,4)\mid(2,4)\mid(4)$ in Example 4.1. Theorem 4.2
gives the nonemptiness criterion. [Accepted manuscript, §4](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=17) · [Accepted manuscript, §6](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=23) · [Source bibliography](../Library/PermutationPatterns/barreseelderharrissimpson2026flatfubini.md)

### Exact spectrum

Let $a=(a_1,\ldots,a_m)$ be a nonempty reduced content, with $a_i\ge1$
for each occupied rank in increasing order. The $i$th occupied rank is
$q_i=1+\sum_{j<i}a_j$, one plus the number of competitors at smaller ranks.
Relabeling $q_i$ by $i$ is a bijection to words with exactly $a_i$ copies
of $i$. Its inverse replaces each $i$ by $q_i$. The bijection preserves
strict order and ties, so it preserves the runs and their leader order.

Write $M=\max_i a_i$ and $A_t=\sum_{i\ge t}a_i$. An integer $r$ occurs as
a run count exactly when

$$
a_i\le i\quad(1\le i\le m),\qquad M\le r\le m,\qquad
A_t\ge 2(r-t+1)\quad(2\le t\le r).
$$

If some $a_i>i$, the class is empty. Otherwise the spectrum is the entire
integer interval $[M,R]$, with attained endpoints and

$$
R=\min\!\left(\{m\}\cup
\left\{t-1+\left\lfloor A_t/2\right\rfloor:2\le t\le m\right\}\right).
$$

In particular $M-1$ and $R+1$ are the nearest strict integer bounds outside
the spectrum. The suffix totals and both endpoints can be computed in one
pass from right to left.

## Motivation

For a nonempty word, the number of strict-ascent runs equals its length
minus its number of strict adjacent ascents. The latter is the frozen
word statistic, and the fixed-content question imposes strict order on
the leaders of the resulting runs. [WordAscents](../D5/S3/Combinatorics/Permutation/WordAscents.lean)

## Gap

Theorem 4.2 of the original source settles admissibility. Lemma 5.2
attains the numerical minimum $M$ with weakly increasing leaders. The
construction can repeat leaders even on admissible content, so attaining
the lower bound with strictly increasing leaders also requires an argument.
[Accepted manuscript, Lemma 5.2](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=21)

## Route

Write $\ell_j$ and $e_j$ for the first and last labels of run $j$. A
strictly increasing run contains at most one copy of $i$, and a run
containing $i$ has leader at most $i$. Because the leaders are distinct,
there are at most $i$ eligible runs for label $i$. This gives $a_i\le i$
and $a_i\le r$, while the number of distinct leaders gives $r\le m$ and
$\ell_j\ge j$.

At every boundary, maximality gives $e_j\ge\ell_{j+1}>\ell_j$, so each
nonfinal run has different first and last positions. For $2\le t\le r$,
count the leaders of runs $t,\ldots,r$ and the ends of runs
$t-1,\ldots,r-1$. All these labels are at least $t$, and all the positions
are distinct, including the first and last positions of runs contributing
both. There are $2(r-t+1)$ such positions.

Conversely, assume the inequalities hold and reserve one copy of each
label $1,\ldots,r$ as the leader of its corresponding row. For
$t=r,r-1,\ldots,2$, put one unused occurrence of label at least $t$ in row
$t-1$. Among the $A_t$ eligible occurrences, $r-t+1$ are reserved leaders
and $r-t$ have been used at higher thresholds. At least one remains. Each
such choice exceeds its row's leader.

For a label $i$, the eligible rows are $1,\ldots,\min(i,r)$. Its $c_i$
already assigned copies occupy distinct eligible rows. Its reserved copy,
if present, is in row $i$, and each chosen boundary copy is in a different
row of index strictly less than $i$. Place the remaining $a_i-c_i$ copies
in distinct eligible rows that do not yet contain $i$. There are enough
since $a_i-c_i\le\min(i,r)-c_i$. Assign each label independently because
different labels use different slots in each row. Sort each row in strictly
increasing order. At the junction into row $t$, the preceding row ends
at a label at least $t$, and row $t$ starts at $t$. The junction is a weak
descent and each row is precisely one maximal strict-ascent run. Restoring
the competition ranks gives the desired ranking.

For admissible content choose $v$ with $a_v=M$. Then $v\ge M$. For
$2\le t\le M$, the suffix contains one occurrence of each label
$t,\ldots,M$ and the $M-1$ additional copies of $v$, so
$A_t\ge (M-t+1)+(M-1)\ge 2(M-t+1)$. Thus $r=M$ is feasible, also when
$M=1$ and the test is empty. Each tested suffix bound is equivalent to
$r\le t-1+\lfloor A_t/2\rfloor$. For $t>r$ the latter holds automatically.
This gives the formula for $R$ and proves that every intervening integer
occurs. For instance, content $(1,2)$ realizes $M=R=2$ by $12\mid2$,
using a tie at the junction and a singleton final run.

## Falsifier

A ranking outside the proposed interval with strictly increasing run
leaders, or an admissible content and a count inside the interval for
which no ranking exists, would refute the claim. Counting distinct
positions and constructing rows rule out these respective failures.

## Evidence

The scratch Lean replay checks descending threshold matching, per-label
capacity, and the numerical minimum and cutoff. The text proves the full
equivalence for actual rankings. [Registered criterion](https://github.com/the-omega-institute/trureturing/issues/37718#issuecomment-7315713241)

## Triage

Question (6) is resolved in the earlier public manuscript *Run polynomials
of strictly flattened Fubini rankings*, Theorem 3.2, p. 4, Eq. (4). The
manuscript is unsigned and the repository is published under the account
`xieboyan1`. Its zero-based notation has $h=m-1$ and suffix total
$S_i=A_{i+2}$ for $0\le i<h$. The term $S_h=0$ contributes the cap $m$,
so its two endpoints are exactly $M$ and $R$. It counts suffix positions
in blocks ending at right-to-left minima and uses the same descending
occurrence matching and per-label capacity argument. The proof above
corroborates the interval directly with maximal runs. [Issue #37718 and prior-source attribution](https://github.com/the-omega-institute/trureturing/issues/37718#issuecomment-7316213429) · [Earlier source bibliography](../Library/PermutationPatterns/anonymous2026runpolynomials.md)

## ASSUMED-UNVERIFIED

The real-name authorship and peer-reviewed publication of the earlier
manuscript remain unverified.
