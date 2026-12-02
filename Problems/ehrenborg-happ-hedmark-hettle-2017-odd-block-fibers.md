---
slug: ehrenborg-happ-hedmark-hettle-2017-odd-block-fibers
bibkey: ehrenborghapphedmarkhettle2017boxpolynomials
doi: 10.48550/arXiv.1708.09804
url: https://arxiv.org/abs/1708.09804v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Invariants/RestrictedGrowthLabelOccurrences
---

# Odd block partitions and equal fibers in Question 9.4

## Problem

Question 9.4 asks for a map from partitions of $[m+2r]$ into $2r$ odd-sized blocks to partitions of $[m+r]$ into $r$ blocks in which the minimum of the $i$th block has parity $i$, with every fiber of size $2^m$. Blocks are ordered by their least elements. The literal target works for even $m$. For all $m\ge0$, the corrected target also requires that the number of positions after the last block minimum be even. Below, an explicit bijection with a free binary word proves the fiber count. [Question 9.4, p. 21](https://arxiv.org/pdf/1708.09804v1#page=21) · [Source note](../Library/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials.md)

## Motivation

A partition with $r$ blocks gives a restricted-growth word by numbering the blocks by increasing minimum and recording the block index at every position. Conversely, the sets of positions carrying each letter are the blocks. The first occurrences of the distinct letters are called records and occur in the order $1,2,\ldots,r$. In particular, a word $1\,w_1\cdots r\,w_r$ with letters of $w_i$ in $[i]$ is the word of a unique partition in this standard order. The `mem_words_iff` theorem in the frozen motivation module identifies its reverse-chronological generator with the chronological restricted-growth predicate at each length. [Restricted-growth words](../D5/S1/Recurrence/Invariants/RestrictedGrowthLabelOccurrences.lean) · [Issue #37379](https://github.com/the-omega-institute/trureturing/issues/37379)

## Gap

For $(m,n)=(1,2)$, hence $r=1$, the source consists of partitions of $[3]$ into two odd-sized blocks and is empty. The literal target consists of the single partition $\{\{1,2\}\}$, with word $11$ and first minimum $1$. The printed equality would give $0=2^1\cdot1$. For every odd $m$ and $r\ge1$, the source is empty because $2r$ odd sizes sum to an even integer. The literal target contains the first $r-1$ singleton blocks and the block $\{r,r+1,\ldots,r+m\}$.

Write the word of a target partition uniquely as $1\,w_1\,2\,w_2\cdots r\,w_r$, with letters in $w_i$ from $[i]$. The position of the first $i$ is $i+\sum_{h<i}|w_h|$. Successive first-occurrence parities therefore require each of $|w_1|,\ldots,|w_{r-1}|$ to be even. Since $\sum_i|w_i|=m$, even $m$ forces even $|w_r|$. For odd $m$, the extra condition $|w_r|$ even gives an empty corrected target, in agreement with the source. This final segment already has even length in the restricted-growth word generating function used in Proposition 4.2 at $n=2r$. [Proposition 4.2 and its generating function, pp. 10–11](https://arxiv.org/pdf/1708.09804v1#page=11) · [Proposition 4.3, p. 11](https://arxiv.org/pdf/1708.09804v1#page=11)

## Route

### Deletion and insertion on actual partitions

Put $[q]=\{1,\ldots,q\}$, including $[0]=\varnothing$. For $m,r\ge0$, let $\mathcal O_{m,r}$ be the partitions of $[m+2r]$ into $2r$ odd-sized blocks. Let $\mathcal W_{m,r}$ be the words $1\,w_1\cdots r\,w_r$ with letters of $w_i$ in $[i]$, each $|w_i|$ even and $\sum_i|w_i|=m$. At $r=0$, the empty partition and the empty word occur for $m=0$, and both sets are empty for $m>0$.

For $r\ge1$ and $N=m+2r$, remove $x=N-1$ and $y=N$ from an odd partition. There are three cases.

1. If both lie in singleton blocks, delete the two singleton blocks. This gives an element of $\mathcal O_{m,r-1}$. Its inverse adds $\{x\}$ and $\{y\}$ as singleton blocks.
2. If both lie in the same block, its odd size is at least three. Its remainder is nonempty and odd. Keep the resulting element of $\mathcal O_{m-2,r}$ and mark that block twice as an ordered pair. Its inverse puts both $x,y$ into the marked block.
3. If the two blocks are distinct and at least one is nonsingleton, let $A,B$ be their remainders after deletion, in the order associated to $x,y$. Both remainders have even size and their union is nonempty. Move $z=\min(A\cup B)$ from its remainder to the other. The donor had even size at least two, so both resulting blocks are nonempty and odd. Mark them in the same order of ancestry, first the changed $A$ and then the changed $B$, even if their order by minimum changed. The result lies in $\mathcal O_{m-2,r}$ with a pair of distinct marked blocks.

For the inverse in the third case, take the marked blocks in their recorded order and move the least element of their union from its current block to the other. Their union has never changed, so it is the same element $z$. The new first and second remainders are even and one may be empty. Put $x$ into the first and $y$ into the second. Their union before reinsertion was nonempty, so at least one restored block is nonsingleton. Moving the least element twice reverses the transfer exactly and the ancestry order restores $x$ and $y$ to their original blocks. The equality or inequality of the marks distinguishes the two cases with $2r$ surviving blocks. The cases with marks require $m\ge2$ because a partition of $[N-2]$ into $2r$ nonempty blocks has $N-2\ge2r$.

### Encoding with $m$ independent bits

We construct $\mathcal O_{m,r}\simeq\mathcal W_{m,r}\times\{0,1\}^m$ recursively, with the empty case as above. In the singleton case, recursively encode the smaller partition and append the record letter $r$ to its word. Keep all bits. In either marked case, recursively encode the smaller partition and order its $2r$ blocks by their minima. For each marked index $k$ in order, express $k=2\ell-1+\varepsilon$, with $\ell\in[r]$ and $\varepsilon\in\{0,1\}$. Append the two letters $\ell$ as ordinary letters in the last segment and append their two bits in the same order. Appending two letters preserves the even length of that segment. The recursions decrease the number of underlying elements by two.

In the reverse direction, a word with $w_r$ empty ends in the record letter $r$. Delete it, retain the bits, decode recursively, and adjoin the singleton blocks $\{x\},\{y\}$. If $w_r$ is nonempty, its even length is at least two. Remove its last two letters and the last two bits and decode the shorter input. For each removed letter $\ell$ and its corresponding bit $\varepsilon$, mark block $2\ell-1+\varepsilon$ in the decoded partition, in the order of the removed letters. Carry out the insertion for equal or distinct marks. Both branch conditions are exactly the ones created by the forward map. Every ordered pair of marked indices is allowed, including repeated indices. At $(m,r)=(0,0)$ the empty partition, word and bit string correspond. When $m=0$ and $r>0$, only singleton deletion and insertion occur. When $r=1$, deleting the only record with empty tail can only occur at $m=0$.

Induction on $m+2r$ now proves that both compositions are identities. Projection to $\mathcal W_{m,r}$ and decoding its block labels give a map to actual target partitions. For a given target, every length-$m$ bit string decodes to one source partition, and different strings decode to different partitions. This gives exactly $2^m$ elements in every fiber.

For example, take $m=r=2$ and the blocks $\{1,3,6\},\{2\},\{4\},\{5\}$. The ordered remainders for $x=5,y=6$ are $\varnothing,\{1,3\}$. Moving $1$ gives marks $\{1\},\{3\}$ in the all-singleton partition of $[4]$, whose indices $1,3$ give letters $1,2$ and bits $0,0$. The shorter word $12$ extends to $1212$ with bits $00$. Decoding moves $1$ back before restoring $5$ and $6$ in order.

## Falsifier

A source partition that fails the deletion and insertion round trip or a corrected target and bit string that fail the insertion and deletion round trip would refute the construction. Distinct marked blocks can produce an empty remainder in either position. The literal odd-$m$ claim fails at $(m,n)=(1,2)$.

## Evidence

Rényi gives the fixed-block-count exponential generating function in §2, equation (2.22). Carlitz's *Set Partitions*, equation (2.22) on p. 332, gives the two-step count $U(N+2,k)=U(N,k-2)+k^2U(N,k)$. At $k=2r$ the three deletion cases above realize that recurrence on partitions. The preceding recurrence is derived in Carlitz by differentiation and coefficient comparison. [Rényi, pp. 88–89](https://real-j.mtak.hu/499/1/MATFIZ_16.pdf) · [Carlitz, Fibonacci Quarterly 14 (1976), pp. 327–342](https://www.fq.math.ca/Scanned/14-4/carlitz.pdf)

The distinct journal article by Ehrenborg, Hedmark and Hettle gives the record decomposition in the proof of Theorem 1, the odd-block generating function in Theorem 5 and the complete homogeneous symmetric function count in Corollary 6. Its §4 asks for a bijective proof of Corollary 6. At $m=2d$ and $n=2r$, the corrected target has $h_d(1^2,\ldots,r^2)$ objects, since each adjacent pair in $w_i$ has $i^2$ choices. The $m$ bits supply the factor $2^m$, giving $h_d(2^2,4^2,\ldots,(2r)^2)$ by homogeneity. Matsumoto and Novak already give an equivalent paired-label target model for the even central factorial number. The explicit conversion and its inverse appear in the library note. [Journal of Integer Sequences 20 (2017), Article 17.5.5](https://cs.uwaterloo.ca/journals/JIS/VOL20/Ehrenborg/ehren4.pdf) · [Central factorial numbers and paired labels](../Library/RecurrenceAlgebraic/carlitzriordan1963centraldifferences.md)

The separate Q9.4 implementing seat reports that `OddBlockFibers.q94_even_tail` checks every corrected fiber on actual labeled partitions. The carrier-bridge seat reports that `OddBlockBridge.literal_q94_iff` checks the literal uniform-fiber assertion exactly for even $m$ or $r=0$. The carrier equivalence `OddBlockBridge.oddBlocksEquiv` composes the corrected fiber bijection with the label correspondences. These are scoped worker reports. [Scratch build scope and source digests](ehrenborg-happ-hedmark-hettle-2017-stirling-sign-involution.md#evidence)

## Triage

Theorem. The fiber construction proves the literal claim for even $m$ and the tail-corrected claim for all nonnegative $m$. The source is empty and the literal target is nonempty for odd $m$ and positive $r$.

## ASSUMED-UNVERIFIED

The cited sources establish priority for the counts, recurrence and equivalent paired-label target. The literature check found no earlier instance of the specific least-element transfer bijection. Priority for that construction and any journal correction of the four-author preprint remain unverified.
