---
slug: alon-grabarz-grytczuk-wieclawska-2026-question-4-11
bibkey: alonetal2026fairnecklaces
doi: null
url: https://arxiv.org/abs/2612.09956v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk.exists_fair_flip_walk
---

# Alon–Grabarz–Grytczuk–Więcławska Question 4.11, first part

## Problem

Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk and Marta Więcławska, *Fair splitting of necklaces with valued beads*, arXiv:2612.09956v1, §4.6, p. 15. The first part asks, “Is $\operatorname{cut}(N) \le k+2$ for every necklace $N$ with $k$ colours?” [Question 4.11](https://arxiv.org/pdf/2612.09956v1#page=15) · [Library note](../Library/Words/alonetal2026fairnecklaces.md)

An open necklace has linearly ordered bead positions and $k$ occurring colours, each of even multiplicity. A fair ordered bisection puts half the beads of each colour on each side. Its cuts are the changes of side between consecutive positions. On $2m$ beads a fair flipping sequence has $m+1$ rows. Each of the $m$ steps exchanges two opposite-side beads of the same colour. Each bead changes side exactly once, and the final row is the complement of the initial row. The parameter $\operatorname{cut}(N)$ is the least bound on the number of cuts in every row of such a sequence, including both endpoints. [Definition 1.1](https://arxiv.org/pdf/2612.09956v1#page=2) · [§4.1](https://arxiv.org/pdf/2612.09956v1#page=9) · [§4.3](https://arxiv.org/pdf/2612.09956v1#page=11)

## Motivation

The prior formalization of Conjecture 4.13 supplies a walk in the fair flip graph at budget $k+1$ from some bisection to its complement. Such a walk allows repeated changes of side by a bead. The first part of Question 4.11 asks for a sequence with one change per bead and allows an extra cut per row. [Conjecture 4.13](https://arxiv.org/pdf/2612.09956v1#page=16) · [Conjecture 4.13 dossier](alon-grabarz-grytczuk-wieclawska-2026-conjecture-4-13.md)

## Gap

Proposition 4.9 gives a two-colour block requiring four cuts, and the paper records that two disjoint copies attain $k+2$. With three blocks, the question is whether the four-cut visits can be scheduled within the total cap when all beads must change side exactly once. Both joins count toward the total. [Proposition 4.9](https://arxiv.org/pdf/2612.09956v1#page=13) · [Figure 10 and Question 4.11](https://arxiv.org/pdf/2612.09956v1#page=15)

## Route

Use three copies of $a^6b^2a^2$ with disjoint colour pairs. Restriction to a block preserves fairness, the complementary endpoints and the unique change of side of each bead. Exchanges in the other two blocks leave the restricted row fixed. The local census gives a minimum of two cuts and the unique two-cut row `BBAAAAABBB` up to complementation. Within three cuts, the fourteen fair rows from Figure 10 carry a complement-invariant score. The rare-colour exchange contributes $\pm 2$ to the telescoping score change. The change at bead 4 occurs at a distinct step and contributes at most one in magnitude. Every other step contributes zero. Equal endpoint scores therefore force a visit to at least four cuts in each block. [Figure 10](https://arxiv.org/pdf/2612.09956v1#page=15)

At any such visit under an eight-cut cap, the three internal counts must be $4,2,2$ in some order, and both joins must be uncut. Even internal counts give equal endpoints within each block, so the uncut joins give all block endpoints a common side. Choose a visit per block with times $t_1<t_2<t_3$ and common labels $s_1,s_2,s_3$. If $s_1=s_3$, the block visiting at $t_2$ has identical two-cut rows at $t_1$ and $t_3$, so the exactly-once condition forces it to stay fixed between them. Thus $s_1\ne s_3$. If $s_2=s_1$, the block visiting at $t_1$ has complementary two-cut rows at $t_2$ and $t_3$, so all its changes occur between those times. It has only two cuts at $t_1$. If $s_2=s_3$, the block visiting at $t_3$ has complementary two-cut rows at $t_1$ and $t_2$, so all its changes have occurred by $t_2$. It has only two cuts at $t_3$. Both cases contradict the visit counts.

## Falsifier

The witness is $a^6b^2a^2\,c^6d^2c^2\,e^6f^2e^2$. It has thirty beads and six occurring colours. The multiplicities are eight for $a,c,e$ and two for $b,d,f$. Every fair flipping sequence on this word has a row with at least nine cuts, exceeding $6+2$.

## Evidence

`D5/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound.claim` is a closed `Prop`. A surjective map `Fin (2 * m) → Fin k` represents the $2m$ ordered positions and the $k$ occurring colours. The claim assumes even fibres and uses `Bisection colour (k + 2)` for all $m+1$ rows. This type enforces fairness and the cut cap on each row. Adjacency represents the same-colour exchange, `complement` swaps the shares, and a unique sign-change index for each position expresses the exactly-once condition. These clauses also recover the matching in §4.1, since every exchange uses two previously unflipped beads on their initial opposite sides.

`D5/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound.result` has type `¬ claim`. It applies the universal claim to `m = 15`, `k = 6` and the literal colour word above. The cut decomposition includes the two joins, and the contradiction uses the cut cap on all sixteen rows. The formal endpoint supplies a lower bound of nine cuts for the witness. Attainability at nine is outside its scope.

## Triage

The first part of Question 4.11 is a first-tier named external problem. The second part asks whether there is an absolute constant $C$ with $\operatorname{cut}(N)\le k+C$ for every such necklace. The counterexample forces $C\ge 3$ for any such bound, and the existence of $C$ is unresolved by this result. [Question 4.11](https://arxiv.org/pdf/2612.09956v1#page=15)

## ASSUMED-UNVERIFIED

The bounded source check covers arXiv v1, the repository dossier for Conjecture 4.13 and GitHub issue searches. Worldwide priority and the status of Question 4.11 in source revisions beyond v1 remain unverified.
