---
slug: barrese-elder-harris-simpson-fixed-content-weak-ascents
bibkey: barreseelderharrissimpson2026flatfubini
doi: 10.26493/2590-9770.1883.9e1
url: https://adam-journal.eu/index.php/ADAM/article/download/1883/1715
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/WordAscents
---

# Sharp fixed-content run counts with weak ascents

## Problem

Kenny Barrese, Jennifer Elder, Pamela E. Harris and Anthony Simpson ask in §6,
item (5) of *Enumerating flat Fubini rankings*:

> Determining a strict upper bound for the number of runs in a strictly flattened Fubini ranking with runs of weak ascents and having a given content.

The runs are maximal contiguous nondecreasing blocks. Their first entries
increase strictly, so a tie stays within a run and each boundary is a strict
descent. [Accepted manuscript, §§2 and 6](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=23) · [Source bibliography](../Library/PermutationPatterns/barreseelderharrissimpson2026flatfubini.md)

### Exact spectrum

Let $a=(a_1,\ldots,a_m)$ be any nonempty reduced content, with $a_i\ge1$ for
each occupied rank in increasing order. The occupied competition ranks are
$q_i=1+\sum_{j<i}a_j$, since $q_i$ is one plus the number of competitors
at smaller ranks. Relabeling $q_i$ by $i$ is a bijection to words with $a_i$
copies of $i$. Its inverse replaces each $i$ by $q_i$. Both maps preserve
all comparisons and therefore the run boundaries and leader order.

Put $A_t=\sum_{i>t}a_i$. An integer $r$ occurs as a run count exactly when

$$
1\le r\le m,\qquad A_t\ge 2(r-t)+1\quad(2\le t\le r).
$$

Equivalently, the counts are all of $1,\ldots,R$, where

$$
R=\min\!\left(\{m\}\cup
\left\{t-1+\left\lfloor\frac{A_t+1}{2}\right\rfloor:2\le t\le m\right\}\right).
$$

The maximum $R$ is attained. The least integer strictly above every count
is $R+1$. The suffix totals and the maximum can be evaluated in one pass
from right to left.

## Motivation

For a nonempty word, the number of weak-ascent runs is one plus the
number of strict ascents in the reversed word. The frozen adjacent-ascent
statistic counts these boundaries, and the fixed-content question adds the
constraint on their run leaders. [WordAscents](../D5/S3/Combinatorics/Permutation/WordAscents.lean)

## Gap

Lemmas 5.3 and 5.4 give the one-run case and the support-size bound.
Theorem 3.10 maximizes over varying contents at a fixed length, and
Theorem 3.12 allows equal leaders. The fixed-content question requires
an attained maximum for each prescribed content with strict leaders.
[Accepted manuscript](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)

## Route

Let $\ell_j$ and $e_j$ be the first and last labels of run $j$. The $r$
distinct leaders satisfy $\ell_j\ge j$, hence $1\le r\le m$. Every boundary
satisfies $e_j>\ell_{j+1}>\ell_j$, so each nonfinal run has different first
and last positions. For $2\le t\le r$, the ends of runs $t-1,\ldots,r-1$
and the leaders of runs $t+1,\ldots,r$ all have labels greater than $t$.
These positions are different, including within a run that contributes both
positions. The resulting count is $(r-t+1)+(r-t)=2(r-t)+1$.

Conversely, assume the inequalities hold. Reserve one copy of each label
$1,\ldots,r$ as the leader of its corresponding block. At threshold $t$
there are $A_t-(r-t)\ge r-t+1$ unreserved occurrences greater than $t$.
Visit $t=r,r-1,\ldots,2$ and choose one unused occurrence greater than $t$
for block $t-1$. Each of the $r-t$ earlier choices met a higher threshold,
so at least one eligible occurrence remains. Copies with equal labels can
be chosen for different blocks as separate occurrences.

Put every leftover occurrence in block $1$ and sort each block in
nondecreasing order. Each block keeps its prescribed leader because a
chosen occurrence exceeds that leader and $1$ is the least label of the
entire word. At the junction into block $t$, the preceding block ends with
a value at least its chosen occurrence, which is greater than $t$. Therefore
every block ends at a strict descent or the end of the word. Concatenating
the blocks and restoring the occupied ranks realizes exactly $r$ maximal
runs with the required content.

For $t\le r$ the suffix inequality rearranges to
$r\le t-1+\lfloor(A_t+1)/2\rfloor$. For $t>r$ this upper bound already
holds because $r\le t-1$. This proves the interval formula. At $r=1$ there
are no thresholds, and sorting the whole word gives the unique one-run
ranking, including when $m=1$. For $m\ge2$, $A_m=0$ rules out $r=m$.
For example, $a=(1,1,1,2)$ has $R=3$, attained by the packed word
$14\mid24\mid3$. The two occurrences of label $4$ are both needed.

## Falsifier

A word of the stated content with strictly increasing run leaders that
violates a suffix inequality would refute necessity. A feasible pair
$(a,r)$ with no such word would refute sufficiency. The position count
and the construction rule out both failures.

## Evidence

The scratch Lean replay checks the word-level equivalence, interval,
attainment and uniqueness of the one-run word using lists and multisets
of packed labels. The competition-rank reformulation is proved in the
text. [Registered criterion](https://github.com/the-omega-institute/trureturing/issues/37717#issuecomment-7315722125)

## Triage

Question (5) is resolved by the written proof on all positive reduced
contents. The issue records the proposed suffix criterion. Question (6)
uses strict ascents within runs and admits a different spectrum, as
content $(1,2)$ shows. [Issue #37717](https://github.com/the-omega-institute/trureturing/issues/37717) · [Question (6) dossier](barrese-elder-harris-simpson-fixed-content-strict-ascents.md)

## ASSUMED-UNVERIFIED

The bounded literature review located no earlier exact formula for
Question (5). Historical priority remains undetermined.
