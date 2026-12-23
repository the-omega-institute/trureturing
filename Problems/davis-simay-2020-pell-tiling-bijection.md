---
slug: davis-simay-2020-pell-tiling-bijection
bibkey: davissimay2020further
doi: 10.1080/00150517.2020.12427572
url: https://arxiv.org/abs/2001.11089v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/PellCompanionGcd
---

# A bijection for the Davis–Simay Pell sum

## Problem

Definition 2.1 counts tilings by $a_s(r,m)$ on a board of $m+r+s$ cells with exactly $r$ red unit tiles and with the final $s$ tiles white. Every white tile has a positive integral length. Further white tiles can precede the required suffix. Set $a_s(r,m)=0$ for negative $m$, since $r$ red cells and the $s$ required white tiles already use at least $r+s$ cells.

The Pell normalization in §3.6 is $P(0)=0$, $P(1)=1$, and $P(j+2)=2P(j+1)+P(j)$. Proposition 3.45 prints $P(n)$ as the sum below, and the preceding paragraph requests a combinatorial proof. The indexing required by the source tilings is

$$
P(n+1)=\sum_{i=0}^{\lfloor n/4\rfloor}a_{2i}(2i+1,n-4i)\qquad(n\ge0).
$$

[Preprint, Definition 2.1 and §3.6](https://arxiv.org/pdf/2001.11089v1#page=16) · [Journal, pp. 302 and 317–318](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf) · [Source note](../Library/RecurrenceAlgebraic/davissimay2020further.md)

## Motivation

The standard Pell recurrence also governs tilings by unit squares in two colors and dominoes in one color. A reversible map from the constrained two-toned tilings explains both the count and its shift. The frozen Pell recurrence uses the same initial values. [Pell recurrence](../D5/S1/Recurrence/PellCompanionGcd.lean) · [Issue #37670](https://github.com/the-omega-institute/trureturing/issues/37670)

## Gap

The published generating-function method needs two corrections. Put $u=(1-x)/(1-2x)$. The $2i+2$ white composition gaps and the $2i$ terminal excess lengths contribute $x^{4i}u^{2i+2}(1-x)^{-2i}$. Summing gives $u^2\sum_{i\ge0}(ux^2/(1-x))^{2i}=1/(1-2x-x^2)$, whose degree-$n$ coefficient is $P(n+1)$. The printed inner power in $u^2\sum_{i\ge0}(ux^{2i}/(1-x))^{2i}$ gives $x^{4i^2}$ in place of $x^{4i}$. With the printed power, the coefficient of $x^8$ is 984 instead of 985. The combinatorial invitation requires a bijection that recovers the number of red squares, all the white tile boundaries and the lengths of the ordered terminal white tiles. [Journal, pp. 317–318](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf)

## Route

### Source tilings

Fix a summand and put $s=2i$ and $m=n-4i$. Its board has length $m+(s+1)+s=n+1$. Remove exactly the last $s$ white tiles, retaining their order and recording their lengths $1+q_1,\ldots,1+q_s$. Split the remaining board at its $s+1$ red squares. Write the resulting white compositions in order as $U,V,G_1,\ldots,G_s$, keeping all empty gaps. For a composition $C$ let $w(C)$ be its total length. Then

$$
w(U)+w(V)+\sum_{j=1}^s\bigl(w(G_j)+q_j\bigr)=m.
$$

Conversely, this data uniquely recovers the board by inserting a red square between each consecutive pair of gaps and appending the $s$ positive white lengths in order. When $s=0$ only $U$ and $V$ are present and no white tiles are removed. For $s>0$ the gap $G_s$ can be nonempty.

### Encoding and decoding

Use two unit-square colors $0,1$ and a domino $D$ of length two. Let $E(C)$ encode each part $a$ as $0^{a-1}1$. Its length is $w(C)$, and its image consists of the empty word and the words ending in $1$. For $q\ge0$ the word $E(C)0^q$ represents $(C,q)$ bijectively. Its $1$'s delimit successive whole tiles and its trailing zeros give $q$. An all-zero word decodes to an empty composition and all its length in $q$.

Encode the first two gaps with a word $H$ of length $w(U)+w(V)$ having zero or one domino.

- For two empty gaps, take $H$ empty.
- For just $U$ nonempty, take $H=E(U)$. For just $V$ nonempty, change the final $1$ in $E(V)$ to $0$. On any nonempty domino-free $H$, its final color identifies the case and changing the last color back when necessary recovers the gap.
- For two nonempty gaps, write $E(U)=u1$ and $E(V)=v1$. Set $H=uDv$. Splitting at $D$ and appending $1$ to each resulting word recovers both gaps even if $u$ or $v$ is empty.

Send the source to the board

$$
H\,D E(G_1)0^{q_1}\,D E(G_2)0^{q_2}\cdots D E(G_s)0^{q_s}.
$$

The $s$ mandatory dominoes account for $2s$ cells, one red separator and one required white tile baseline per block. Together with the encoded square lengths and the length of $H$, this gives $m+2s=n$ cells. The red separator between $U$ and $V$ accounts for the one-cell difference between the original and target boards.

For the inverse, count the dominoes $d$, set $i=\lfloor d/2\rfloor$ and $s=2i$. The board has at least $2s=4i$ cells. When $d$ is even, take everything before the first domino as $H$, or the entire board if $d=0$. When $d$ is odd, take everything before the second domino as $H$, or the entire board if $d=1$. Thus $H$ contains exactly the optional first domino in the odd case. Each of the other $s$ dominoes begins one block, ending just before the next domino or at the board end. Decode each following square word into $(G_j,q_j)$. Adjacent dominoes give an empty square word. Recover $(U,V)$ from $H$. The recovered weights sum to $m=n-2s$, so reinserting the red squares and the ordered terminal whites recovers a source board of length $n+1$. The forward map produces exactly the delimiters used by this inverse and each local encoding has the inverse described above. Both composites are identities.

### Counting the target boards

If $Q(n)$ counts the output boards, $Q(0)=1$ and $Q(1)=2$. At length $n+2$ the first tile gives two choices of unit square followed by a board of length $n+1$, or one domino followed by a board of length $n$. The recurrence is $Q(n+2)=2Q(n+1)+Q(n)$. Induction gives $Q(n)=P(n+1)$, including the empty output board at $n=0$.

## Falsifier

At $n=0$ the printed equality has $P(0)=0$ on the left and $a_0(1,0)=1$ on the right, with the single red square its sole tiling. At $n=1$ its right side is $2$ and $P(1)=1$. A construction requiring terminal whites of unit length would also miscount $a_2(3,1)=6$. In four of these tilings there is a unit white tile in one of the four gaps, and in the other two a terminal white tile has length two.

## Evidence

The issue coordinator proposed the bijection. Two independent forecasters assessed the shifted Pell claim. A separate source reviewer checked the source tilings in both editions and both directions of the written bijection. Lean 4.35.0 compiled `DavisSimay.Pell.tilingPellEquiv` on the literal source tilings for all $n$, `DavisSimay.Pell.tilingSum_eq_pell_succ`, and `DavisSimay.Pell.tilingSum_zero_disagreement`. Each reports `propext`, `Classical.choice`, and `Quot.sound`. The Lean equivalence likewise uses the first two gaps for the optional domino. Its local encoding moves selected squares from the initial tiles to the domino, which gives a variant of the written last-square encoding. [Public preregistration](https://github.com/the-omega-institute/trureturing/issues/37670#issuecomment-7314229320) · [Lean replay](https://github.com/the-omega-institute/trureturing/issues/37670#issuecomment-7315129139) · [Proof and settlement](https://github.com/the-omega-institute/trureturing/issues/37670#issuecomment-7315181405) · [Terminal report](https://github.com/the-omega-institute/trureturing/issues/37670#issuecomment-7315206690)

## Triage

The printed claim is refuted and the corrected claim is proved for every $n\ge0$ by an explicit bijection. Simay's 2018 OEIS entry gives the correct shift, and the paper’s generating-function method yields the same identity with the index and inner exponent corrected. This dossier answers the authors' request for a combinatorial proof. [OEIS A000129](https://oeis.org/A000129/internal) · [Conjecture 3.44 dossier](davis-simay-2020-maximal-composition-runs.md)

## ASSUMED-UNVERIFIED

The literature review located earlier uses of the Pell tiling model and of the constrained source tilings. Priority for a combinatorial proof of this particular sum and the existence of an author-issued correction remain unverified. [Literature and search limits](../Library/RecurrenceAlgebraic/davissimay2020further.md)
