---
bibkey: alonetal2026fairnecklaces
authors: Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska
year: 2026
title: Fair splitting of necklaces with valued beads
doi: null
url: https://arxiv.org/abs/2612.09956v1
claim: "Conjecture 4.13 asks for a walk from a fair bisection of an open necklace in which each of the k colours has even multiplicity to its complement in the flip graph with at most k+1 cuts."
strata_touched:
  - D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion
  - D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions
  - D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk
license: citation-only
triage: anchor
---

# Fair splitting of necklaces with valued beads

## Verified locator

https://arxiv.org/abs/2612.09956v1

The saved versioned arXiv record gives these four authors and the v1 submission on 6 December 2026. The v1 PDF defines fair splitting and cuts in Definition 1.1, p. 2, defines the flip graph in §4.7, p. 15, and states Conjecture 4.13 in §4.7 on printed and PDF page 16. [Version 1 primary text](https://arxiv.org/pdf/2612.09956v1#page=16)

## Source statement

> For every necklace N with k colours, each occurring an even number of times, the flip graph Gₖ₊₁(N) contains a walk from some fair bisection to its complement.

An open necklace is a linearly ordered list of bead positions. In a fair ordered bisection the two shares contain equally many beads of each colour. The cuts occur at consecutive positions assigned different shares. The vertices of $G_r(N)$ are the fair bisections with at most $r$ cuts, and each edge exchanges two same-colour beads on opposite sides. Complementation exchanges the shares. A walk allows repeated exchanges involving the same bead. [Section 4.7](https://arxiv.org/pdf/2612.09956v1#page=15)

Proposition 4.12 deduces the existence of a fair EF1 bisection for every valuation from such a walk. Its quantifiers allow the selected bisection on the walk to depend on the valuation. The paper's separate flipping-sequence question, Question 4.11, requires each bead to change sides exactly once. In the paper's example $a^6b^2a^2$, a walk exists at three cuts and a flipping sequence needs four cuts.

## Formal correspondence

The endpoint uses a colour map from finite ordered positions to a finite colour type. An even fibre size is the per-colour hypothesis. A subset of positions specifies the first share and its complement specifies the second. The cardinality balance, consecutive sign changes, same-colour exchange and complement give the vertex, edge and endpoint conditions in §4.7. Empty fibres are allowed by evenness. The empty necklace has the empty assignment and a walk of length zero.

The proof route uses an exact maximum of cuts over extensions of a partial sign assignment, the connected graph of fair completions, and the octahedral Tucker lemma via finite chain parity. The source supplies the conjecture and the implication in Proposition 4.12. The formal endpoint concerns the walk itself.

The bounded preregistration search used the title, arXiv identifier and flip-graph terms and found no exact prior resolution in those searches. [Preregistration #41764](https://github.com/the-omega-institute/trureturing/issues/41764)
