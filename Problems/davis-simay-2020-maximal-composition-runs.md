---
slug: davis-simay-2020-maximal-composition-runs
bibkey: davissimay2020further
doi: 10.1080/00150517.2020.12427572
url: https://arxiv.org/abs/2001.11089v1
triage: theorem
motivation_gids:
  - D5/S1/Words/Compositions/ConstantBlocksDistinctRunSums
---

# Davis–Simay Conjecture 3.44 on maximal runs

## Problem

A composition of a nonnegative integer $n$ is an ordered list of positive integers summing to $n$. The empty list is the unique composition of zero. For positive integers $k$ and $\ell$, let $R(n,k,\ell)$ count all marked occurrences of maximal runs of exactly $\ell$ consecutive parts equal to $k$ over all compositions of $n$. A composition with two such runs contributes twice. Write $A(m)=a(1,m)$ for $m\ge 0$, the number of tilings of $m+1$ cells with one red unit tile and white tiles of arbitrary positive lengths. Extend $A$ by zero on negative integers and note that $A(0)=1$. Conjecture 3.44 asserts

$$
R(n,k,\ell)=A(n-k\ell)-2A(n-(\ell+1)k)+A(n-(\ell+2)k).
$$

Both editions give the same claim. Proposition 3.40 already uses a zero count for a negative tiling index. [Preprint, §§3.5–3.6](https://arxiv.org/pdf/2001.11089v1#page=16) · [Journal, pp. 316–317](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf) · [Source note](../Library/RecurrenceAlgebraic/davissimay2020further.md)

## Motivation

The frozen composition result on distinct maximal run sums extracts maximal constant blocks from lists. Here each occurrence has a start position, and identical values and lengths can recur in separate runs of one list. [Related frozen module](../D5/S1/Words/Compositions/ConstantBlocksDistinctRunSums.lean) · [Issue #37670](https://github.com/the-omega-institute/trureturing/issues/37670)

## Gap

The paper's Proposition 3.40 counts maximal runs of $k$ across all lengths. Fixing the exact length requires excluding extensions at both ends of the marked block, including the case where both extensions occur. The source formula counts occurrences, so the ordered split must retain the mark. [Proposition 3.40](https://arxiv.org/pdf/2001.11089v1#page=15)

## Route

Put $m=n-k\ell$. First count every marked block of length $\ell$ whose parts equal $k$, including blocks that extend beyond the mark. Split the composition at the two ends of the block. The resulting ordered pair $(L,U)$ of possibly empty compositions has total weight $m$. Its inverse inserts $\ell$ copies of $k$ between $L$ and $U$ and marks the start after the $|L|$ parts of $L$. Thus marks at two positions in one composition remain distinct. Replacing the marked block by one red unit tile identifies these same pairs with the tilings counted by $A(m)$.

Let $E_L$ be the event that $L$ ends in $k$, and let $E_U$ be the event that $U$ begins in $k$. Deleting the last part of $L$ on $E_L$ gives an unrestricted pair of total weight $m-k$. Its inverse appends $k$ to the first component. Deleting the first part of $U$ on $E_U$ gives the same count, with the inverse prepending $k$ to the second component. On the intersection, delete both designated parts to give unrestricted pairs of total weight $m-2k$. Inserting at both designated ends supplies the inverse, including when either remainder is empty. Each unrestricted pair count is the one-red count at its signed weight. A marked block is maximal exactly when neither event occurs. Inclusion–exclusion gives the stated identity.

If $n<k\ell$, the marked set is empty and every term vanishes. At $n=k\ell$ the single mark spans the entire composition and both neighboring gaps are empty. This leaves the term $A(0)=1$.

Proposition 3.40 gives a second derivation. Let $R_{\ge\ell}(n,k)$ count marked maximal runs with at least $\ell$ copies. Deleting the first $\ell-1$ copies in the selected run leaves a marked nonempty maximal run in a composition of $n-(\ell-1)k$. Inserting that many copies at the selected start inverts the deletion. Subtract the analogous count for $\ell+1$. Proposition 3.40 gives the all-length count at weight $t$ as $A(t-k)-A(t-2k)$, which yields the displayed second difference. [Proposition 3.40](https://arxiv.org/pdf/2001.11089v1#page=15)

## Falsifier

The composition $(1,2,1)$ contributes two occurrences to $R(4,1,1)$. The middle mark in $(1,1,1)$ lies in both extension events when $k=\ell=1$. For $n=3$ this gives $R(3,1,1)=5-2\cdot 2+1=2$. A count that drops the start position or omits the intersection fails these checks.

## Evidence

GPT Pro proposed the marked-block proof. Two independent forecasters assessed the run claim. A separate source reviewer checked both editions and the complete written argument. Lean 4.35.0 compiled the equality for all $n\ge0$ and $k,\ell\ge1$, using signed residuals, the finite type of marked starts, and the one-red tiling correspondence. The exact declaration is `DavisSimay.conjecture_3_44`. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. [Public preregistration](https://github.com/the-omega-institute/trureturing/issues/37670#issuecomment-7314227872) · [Lean replay](https://github.com/the-omega-institute/trureturing/issues/37670#issuecomment-7315117630) · [Proof and settlement](https://github.com/the-omega-institute/trureturing/issues/37670#issuecomment-7315181405) · [Terminal report](https://github.com/the-omega-institute/trureturing/issues/37670#issuecomment-7315205326)

## Triage

The identity holds on the full stated domain. Simay recorded the exact formula as a conjecture in 2018. The proof gives the explicit specialization of earlier machinery and validates the marked count. The alternative proof of the Pell identity is a separate question. [Prior formula](https://oeis.org/A034007/internal) · [Pell dossier](davis-simay-2020-pell-tiling-bijection.md)

## ASSUMED-UNVERIFIED

The literature review establishes formula priority and exact derivability from earlier work within the inspected sources. Priority for an explicit all-position proof remains unverified. [Literature and search limits](../Library/RecurrenceAlgebraic/davissimay2020further.md)
