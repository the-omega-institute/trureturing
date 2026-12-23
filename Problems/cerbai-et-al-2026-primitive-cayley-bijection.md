---
slug: cerbai-et-al-2026-primitive-cayley-bijection
bibkey: cerbai2026pattern
doi: null
url: https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions
---

# Two direct bijections for the derivative of primitive Cayley words

## Problem

Cerbai, Claesson, Ernst and Golab prove the identity $\mathrm{Prim}'=\mathrm{Cay}^2$ in Theorem 7.2 using virtual species. They ask for a bijective proof on p. 292, immediately before the separate Conjecture 7.4. For each finite totally ordered set $U$, the task is to construct a bijection $\mathrm{Prim}'[U]\to(\mathrm{Cay}\cdot\mathrm{Cay})[U]$ that commutes with order isomorphisms. [Theorem 7.2, p. 290](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=24) · [Bijection request, p. 292](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=26)

Write $[k]=\{1,\ldots,k\}$, with $[0]=\varnothing$. A Cayley word on $U$ is a surjection $U\to[k]$ for a uniquely determined $k\ge0$, read in increasing position order. A primitive word is nonempty and has distinct letters at adjacent positions. The derivative $\mathrm{Prim}'[U]$ consists of primitive words on $1\oplus U$, where $\star$ is the added minimum. In the product, $U=A\sqcup B$ is an ordered decomposition with surjections $u:A\to[r]$ and $v:B\to[s]$. The subsets may interleave and carry their induced orders. The empty factor uses $[0]$. Under an order isomorphism $\sigma:U\to V$, position labels move by $\sigma$ and numerical letters stay fixed. [Source definitions, §§2–3 and §7](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf)

## Motivation

Each letter fiber is a nonempty block, and ranking the fibers gives an ordered partition. The frozen permutohedron development uses this same representation for a positive number of blocks and relates it to chains of cumulative cuts. Here a single alphabet gap divides the blocks into two ordered families, while the bijection must first convert the primitive input into the word to be cut. [Frozen motivation](../D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions.lean) · [One-bar preferential arrangements, §§1 and 3](https://doi.org/10.37236/2482)

## Gap

The species calculation yields equality of cardinalities. An explicit correspondence must preserve the original position labels, give an inverse on every ordered pair of packed surjections, and commute with increasing relabeling. The standard one-bar cut supplies the last step after a packed word and a gap have been produced. [Theorem 7.2](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=24) · [Barred preferential arrangements](https://arxiv.org/pdf/1206.6354v1)

## Route

### The slot-swap bijection

Write $U=\{x_1<\cdots<x_n\}$. For a primitive $w:1\oplus U\to[k]$ let $w_0=w(\star)=a$ and $w_i=w(x_i)$. Start with a bijection $e_0:\{0,\ldots,k-1\}\to[k]$ from slots to letters. Put $a$ in slot $0$ and put the other letters in increasing order in the positive slots.

At step $i$, record $f(x_i)=j_i=e_{i-1}^{-1}(w_i)$ and swap slots $0$ and $j_i$, so $e_i=e_{i-1}\circ(0\ j_i)$. The invariant $e_{i-1}(0)=w_{i-1}$ and primitivity give $j_i>0$. The swap puts the new letter in slot $0$, preserving the invariant.

For the inverse at this stage, take $k,a$ and any $f:U\to[k-1]$. Start with the same slot arrangement and emit $a$ at $\star$. At $x_i$ emit the current content of slot $f(x_i)$ and swap this slot with slot $0$. The two slots contain distinct letters, so consecutive outputs differ. Starting from the same state, the encoder recovers the unique slot read by the decoder at each step. Conversely, the decoder reading the recorded slot emits the encoder's current letter. Both update the arrangement by the same swap. Induction therefore gives both inverse laws for fixed $k,a$.

For $0\le t\le n$, let $J_t=\{j_1,\ldots,j_t\}$. The support at each prefix is exactly

$$
\{w_0,\ldots,w_t\}=e_0(\{0\}\cup J_t).
$$

At $t=0$ this is the initialization. On its first use a positive slot $j$ still contains $e_0(j)$, since earlier swaps involved only slot $0$ and other positive slots. On a repeated use, if $h$ was the most recent preceding use of $j$, its content is $w_{h-1}$, deposited by the swap at $h$. Thus the first use adds the corresponding initial letter and a repeated use adds no letter. This proves the equality by induction. At $t=n$, the bijectivity of $e_0$ makes surjectivity of $w$ equivalent to surjectivity of $f$.

Set $c=a-1$. The cut by trace values is

$$
A=f^{-1}([c]),\quad B=U\setminus A,\qquad
u(x)=f(x)\ (x\in A),\quad v(x)=f(x)-c\ (x\in B).
$$

Surjectivity of $f$ makes $u$ and $v$ onto $[c]$ and $[k-1-c]$, respectively. Conversely, given $(A,B,u,v)$ with alphabet sizes $r,s$, set $a=r+1$, $k=r+s+1$, and form $f:U\to[k-1]$ by

$$
f(x)=
\begin{cases}
u(x) & x\in A,\\
r+v(x) & x\in B.
\end{cases}
$$

This interleaves the two factors at their original positions and hits every positive slot. Decode it with $k,a$ to get a primitive surjection on $1\oplus U$. From a forward output the two alphabet sizes recover $c$ and $k-1-c$, hence $a,k$, and the join recovers $f$ pointwise. From an arbitrary product input the joined values are at most $r$ exactly on $A$. Cutting at $r$ recovers both subsets and both functions. These inverse laws and the inverse laws for the slot scan prove the bijection.

Given an order isomorphism $\sigma:U\to V$, extend it to send the added minimum to the added minimum. The enumeration on $V$ is $\sigma(x_1),\ldots,\sigma(x_n)$, so the transported word has the same numerical letters in the same scan order. Its slot states and slot choices agree step by step and its trace is $f\circ\sigma^{-1}$. The cut is by value, so the subsets become $\sigma(A),\sigma(B)$ and the factors are transported by the corresponding restrictions of $\sigma$. Thus the forward map commutes with transport. Composing this equality with the two inverses gives the same law for the inverse.

For $U=\varnothing$ the sole input is $(1)$, with $k=a=1$, and both factors are empty. In general the first factor is empty exactly when $a=1$, and the second exactly when $a=k$, by surjectivity. For $w=(3,1,4,1,2,3)$ on $1\oplus[5]$, the initial slot contents are $(3,1,2,4)$ and the trace is $(1,3,3,2,1)$. The output is $(1,2,1)$ on $\{1,4,5\}$ and $(1,1)$ on $\{2,3\}$.

### The ordered lift of Urbanek's bijection

Prodinger attributes the two inverse algorithms for unordered partitions to F. J. Urbanek. The forward algorithm deletes the maximum and moves the other elements of its block to the blocks of their successors. Every surviving block retains its original elements, so its rank among the surviving blocks can be kept. Reversing the positional order gives minimum deletion and predecessor assignment. The rank of the deleted block marks a gap in the surviving block order, yielding the one-bar ordered partition. [Prodinger, 1981, p. 464](https://www.fq.math.ca/Scanned/19-5/prodinger.pdf#page=2) · [Munagi, §2, p. 145](https://www.fq.math.ca/Papers1/55-5/Munagi.pdf#page=2) · [Ahlbach–Usatine–Pippenger, §3](https://doi.org/10.37236/2482)

Explicitly, set $a=w_0$ and delete $\star$. At each remaining position $x_i$, keep the original $w_i$ when $w_i\ne a$, and replace $w_i=a$ by the original predecessor letter $w_{i-1}$. That predecessor differs from $a$. Every letter in $[k]\setminus\{a\}$ keeps all its original occurrences, so the new word is onto that alphabet. Renumber those letters increasingly onto $[k-1]$ and apply the cut at $a-1$ described above.

For the inverse, join the factors at their original positions, recover $a=r+1$, and undo the renumbering to obtain a word on $[r+s+1]\setminus\{a\}$. Prepend $a$ at $\star$. In each maximal constant run of the joined word on $U$, keep the run letter at positions $1,3,5,\ldots$ within the run and insert $a$ at positions $2,4,6,\ldots$. Every noninitial letter remains present at the start of at least one run. Within each run the letters alternate. At a run boundary the next run starts with a different noninitial letter, and the prepended $a$ differs from the first letter on $U$ when $U$ is nonempty.

Under the forward map each even position in a reconstructed run takes its run letter back from the preceding odd position, so the joined word and cut are recovered. Conversely, a run of letter $b$ in a forward output starts at an original $b$. A replaced $a$ has the same output as its predecessor, which was an original non-$a$ letter, and the first position of $U$ already differs from $a$. The only possible original letters in that run are $b,a$, and primitivity forces them to alternate starting with $b$. Thus the inverse also recovers the source. Increasing relabeling preserves predecessor positions, run boundaries, within-run ranks, and numerical letter ranks, so both maps commute with transport. The empty case uses the unique empty trace and prepends $1$. On the example above this construction instead gives the trace $(1,3,1,2,2)$.

## Falsifier

A primitive surjection with a zero recorded slot or a missing positive slot, a product whose joined trace decodes outside the primitive surjections, a failed round trip, or a disagreement under increasing relabeling would refute the corresponding construction. An earlier publication of the same slot algorithm would settle its attribution without affecting either inverse law. [Registered acceptance criteria and forecasts](https://github.com/the-omega-institute/trureturing/issues/37754#issuecomment-7316613640)

## Evidence

The original proposal appears in issue #37754 and predates the forecasts in the registered comment. The source review independently enumerated both carriers for $|U|=0,\ldots,6$, compared the images and both round trips for both maps, and checked the support formula at every prefix of each enumerated slot input. The carrier sizes were $1,2,8,44,308,2612,25988$. [Coordinating issue](https://github.com/the-omega-institute/trureturing/issues/37754) · [Registered forecasts](https://github.com/the-omega-institute/trureturing/issues/37754#issuecomment-7316613640)

A transient Lean 4.35.0 check against pinned official Mathlib verified the slot support formula, the cut and its empty-factor conditions, and the composite equivalence and naturality. The audited axiom closure is contained in $\{\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}\}$. The classical lift is supported by the written proof and the finite checks.

Conjecture 7.4 concerns, for $n\ge1$, half the primitive derivative count, the total letter sum over $\mathrm{Cay}[n]$ divided by $n$, and the sum of fixed-position indices over $\mathrm{Cay}[n]$. The archived *Weighted fixed points of Cayley permutations*, version 1.1.0-candidate, proves these scalars equal. A primitive count recurrence gives $|\mathrm{Prim}'[n]|=K$ for $K=\sum_{w\in\mathrm{Cay}[n]}(k(w)+1)$. Reversal and equal position marginals then yield the total letter sum $nK/2$ and weighted fixed-point sum $K/2$. The archive separately gives the classical marked cut from one barred word to a pair. Its scope paragraph distinguishes that cut from the requested primitive-word bijection. The scripts enumerate packed words, check counts and marginals, and verify archive integrity. [Conjecture 7.4, p. 293](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=27) · [Archived paper and scripts](https://doi.org/10.5281/zenodo.23314214) · [Pinned paper source](https://github.com/ipitchford/cayley-weighted-fixed-points/blob/5d271cc7af9d37f23e40049be88ecca12ba9e3a5/paper.tex)

The 2020 Gus Wiseman comment in OEIS A005649 already gives the shifted primitive-word count as anti-runs and as ordered partitions with no same-block consecutive positions. The entry also records the exponential self-convolution of preferential-arrangement numbers and a Stirling sum. Its word program filters by adjacent differences. [OEIS A005649, text and programs](https://oeis.org/search?q=id:A005649&fmt=text)

## Triage

Both constructions answer the request for a direct bijection on every finite totally ordered set. The classical construction is an ordered lift of the previously published Urbanek bijection combined with the one-bar construction. The distinct slot-swap correspondence is an alternative with priority unassigned. [Bibliographic note and scope of the search](../Library/PermutationPatterns/cerbai2026pattern.md)

## ASSUMED-UNVERIFIED

The checked texts yielded no earlier standalone presentation of the ordered lift in the exact CCEG notation and no earlier publication of the same slot-swap correspondence. Absolute priority and full citation-graph coverage are unverified. The construction here is given as a written proof, with the formal check limited to the slot construction.
