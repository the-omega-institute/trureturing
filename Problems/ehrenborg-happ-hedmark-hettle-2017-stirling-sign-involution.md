---
slug: ehrenborg-happ-hedmark-hettle-2017-stirling-sign-involution
bibkey: ehrenborghapphedmarkhettle2017boxpolynomials
doi: 10.48550/arXiv.1708.09804
url: https://arxiv.org/abs/1708.09804v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Invariants/RestrictedGrowthLabelOccurrences
---

# A sign-reversing involution for Question 9.5

## Problem

Question 9.5 asks for a sign-reversing involution proving “Proposition 4.7”, labelled Corollary 4.7 in the body of the paper. Let $S(q,r)$ count partitions of $[q]$ into $r$ blocks and $T_{q,n}$ count partitions of $[q]$ into $n$ odd-sized blocks, with $[0]=\varnothing$. For all nonnegative $m,r$, with $n=2r$, the identity is
$$
T_{m+2r,2r}=2^m\sum_{k=0}^m(-1)^k S(k+r,r)S(m-k+r,r).
$$
[Question 9.5, p. 21](https://arxiv.org/pdf/1708.09804v1#page=21) · [Corollary 4.7, p. 12](https://arxiv.org/pdf/1708.09804v1#page=12) · [Source note](../Library/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials.md)

## Motivation

Each Stirling number counts actual partitions whose restricted-growth words have a unique decomposition at the first occurrence of each block label. Those decompositions encode the sign as the parity of the sum of cut positions. [Restricted-growth words](../D5/S1/Recurrence/Invariants/RestrictedGrowthLabelOccurrences.lean) · [Issue #37379](https://github.com/the-omega-institute/trureturing/issues/37379)

## Gap

The source proves Corollary 4.7 by factoring a generating function and also by a box-polynomial identity. The involution needs to pair actual partition pairs with opposite signs and identify the survivors with the objects counted on the left after including the factor $2^m$. [Corollary 4.7, p. 12](https://arxiv.org/pdf/1708.09804v1#page=12)

## Route

Assume $r\ge1$. Take a partition of $[k+r]$ and a partition of $[m-k+r]$, each into $r$ blocks. Order blocks in each partition by increasing minimum. The corresponding restricted-growth words are $1\,u_1\cdots r\,u_r$ and $1\,v_1\cdots r\,v_r$, where $u_i$ and $v_i$ have letters in $[i]$. For each $i$, store the concatenation $w_i=u_iv_i$ and the cut $a_i=|u_i|$. With $\ell_i=|w_i|$, recover both partitions by splitting each $w_i$ after $a_i$ letters and inserting the record letters in each word. Every $a_i\in\{0,\ldots,\ell_i\}$ specifies a valid split, the total $\sum_i\ell_i$ is $m$, and the first partition has $k+r$ labels with $k=\sum_i a_i$. Its sign is $(-1)^k$, as in Corollary 4.7.

For each segment, pair the consecutive cut positions $(0,1),(2,3),\ldots$ whenever both positions are at most $\ell_i$. This leaves just the cut $\ell_i$ unmatched when $\ell_i$ is even, including $\ell_i=0$. All cuts are paired when $\ell_i$ is odd. If some cut is paired, choose the least such $i$ and move $a_i$ to its partner. If none is paired, leave the object fixed. Keep the segment words and all other cuts, and recover the resulting two actual partitions as equality classes of positions in the reconstructed words. The sum of cuts changes by one in absolute value on each paired move, so the ground-set sizes move from $(k+r,m-k+r)$ to $(k\pm1+r,m-(k\pm1)+r)$. Since the chosen cut remains paired and all earlier cuts are unchanged, the same first index is chosen on reapplication, which restores the exact partitions. This is an involution reversing the sign on each two-element orbit.

The fixed points have every $\ell_i$ even and every $a_i=\ell_i$. Thus $k=\sum_i a_i=m$ is even, and all fixed points have positive sign. Forgetting the cuts gives a bijection from fixed points to the words $1\,w_1\cdots r\,w_r$ with even segment lengths and total ordinary length $m$. Its inverse puts every segment entirely in the first word and uses $1\,2\cdots r$ for the second. Decorate each signed pair independently with a binary word of length $m$ and leave those bits fixed under the involution. An odd-block partition maps by Question 9.4 to $(w,\mathbf e)$ and therefore to the decorated fixed point $(w,1\,2\cdots r,\mathbf e)$. The reverse direction decodes the first word and bits by the exact inverse for Question 9.4. The signed count of the decorated pairs is therefore $T_{m+2r,2r}$. [Odd-block fiber bijection](ehrenborg-happ-hedmark-hettle-2017-odd-block-fibers.md)

For odd $m$, at least one segment has odd length, so every signed pair cancels, and $m+2r$ cannot be a sum of $2r$ odd sizes. At $m=0$, the two words contain records only and give one positive fixed object with no bits. For $r=0,m>0$, the signed set and odd-block set are empty, using $S(q,0)=0$ for $q>0$. For $m=r=0$, the unique pair of empty partitions is fixed, has positive sign, and corresponds to the empty partition with the empty bit word, using $S(0,0)=T_{0,0}=1$.

For example, with $(m,r)=(2,2)$ the pair $(112,122)$ has $k=1$. The cut after the first ordinary $1$ is paired with cut $0$. Moving it gives $(12,1122)$ with $k=0$. Reapplying at the first level returns $(112,122)$.

## Falsifier

An allowed cut vector that changes the selected index on a second application, or a fixed vector of negative sign, would refute the cancellation argument. Cuts at the upper endpoint have a partner exactly when that endpoint is odd.

## Evidence

Carlitz and Riordan give the exact normalized alternating convolution for even $m$ and $r\ge1$ in their equation (18), p. 97. In their notation put $a=r+m/2$ and substitute $t=r+k$ into the sum for $K_{a-1,r}$. Then $A_{t,r}=S(t,r)$ and $(-1)^{r+t}=(-1)^k$. The central-difference formula of their equation (10) gives $T_{m+2r,2r}=2^mK_{a-1,r}$ in this range. Their proof uses ordinary generating functions. The proof of Theorem 1 in Ehrenborg, Hedmark and Hettle supplies the record decomposition used here. [Carlitz and Riordan, Canad. J. Math. 15 (1963), pp. 94–100](https://doi.org/10.4153/CJM-1963-010-8) · [Normalization and exact substitution](../Library/RecurrenceAlgebraic/carlitzriordan1963centraldifferences.md) · [Journal of Integer Sequences 20 (2017), Article 17.5.5](https://cs.uwaterloo.ca/journals/JIS/VOL20/Ehrenborg/ehren4.pdf)

The original Q9.5 implementing seat reports a scratch check of the involution on actual partition pairs, sign reversal and positive fixed points. Its `OddBlockCuts.corollary_4_7_of_equiv` assumed an equivalence between odd-block partitions and decorated fixed points. The later carrier-bridge seat reports that `OddBlockBridge.oddBlocksEquiv` supplies this equivalence and `OddBlockBridge.oddBlocksFixedPairEquiv` transports it to the fixed subtype of actual partition pairs. The bridge theorem `OddBlockBridge.corollary_4_7` checks the identity for all nonnegative $m,r$ without that hypothesis.

The implementing seats report Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The bridge run compiled Involution, Fibers and Bridge in order using `lean -j 2 -DwarningAsError=true -R "$ARTIFACT_ROOT" -o "$OUT/OddBlockLean/$module.olean" "$ARTIFACT_ROOT/OddBlockLean/$module.lean"`, exit 0 for each. The last run put the first two compiled modules under the same import root on LEAN_PATH, alongside the pinned dependency oleans. The reported endpoint axioms are `propext`, `Classical.choice`, `Quot.sound`. The exact local inputs under `OddBlockLean/` have these SHA-256 digests.

- `Involution.lean` `73677086cbef1ac7b43bd4374840dbf253915c17e5a0cbd8daa0eedd4fd0acf4`
- `Fibers.lean` `3e60f192991a427409fc0b422990da96d08b5ed1d63c628a03ce178bf5c9eb9a`
- `Bridge.lean` `11f03306b8b86237b087241ce5626628964b9fbfa7c8d643dc0666c6ee32c1bb`

The three inputs are local to the implementing seats and have no public download in this delivery. The dossiers supply the written proofs. D5 integration, registration, freeze and strict backend replay were outside the scratch scope.

## Triage

Theorem. The involution proves the stated convolution for every $m\ge0$ and even $n=2r\ge0$.

## ASSUMED-UNVERIFIED

The cited 1963 result establishes priority for the normalized even-$m$ convolution. The literature check found no earlier instance of the particular cut involution on the two restricted-growth words. Priority for that involution remains unverified.
