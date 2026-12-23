---
bibkey: kuangwang2026rainbowdigraphs
authors: Peiru Kuang, Yan Wang
year: 2026
title: Graham’s rearrangement conjecture in finite groups
doi: null
url: https://arxiv.org/abs/2612.02209v1
claim: "Problem 1.3 asks for a directed rainbow path with d minus one arcs in a d-in, d-out digraph properly edge-coloured with d colours."
strata_touched:
  - D5/S3/Combinatorics/Graph/Rainbow/DegreeFive
license: citation-only
triage: anchor
---

## Verified locator

- https://arxiv.org/abs/2612.02209v1
- [Problem 1.3, §1.1, printed p. 2](https://arxiv.org/pdf/2612.02209v1)
- [Original Problem 1.6 and directed graph conventions in §2](https://arxiv.org/pdf/2503.01825v2)

## Degree five

The question of Bucić, Frederickson, Müyesser, Pokrovskiy and Yepremyan uses path length in arcs. The graph is loopless, its arcs are ordered pairs, and opposite arcs can coexist. Proper colouring means that the incoming star and the outgoing star at each vertex are separately injectively coloured. With five neighbours in each star and five colours, each star uses every colour once.

For every nonempty finite host at degree five, a directed path with four distinctly coloured arcs exists. Four distinct centres containing a rainbow three-arc path already suffice if their incoming and outgoing stars are saturated. Under path avoidance, every rainbow ordering of the four centres forces the unused colours at its ends to remain among the centres. For each remaining internal table, actual exterior vertices identify the missing incidence slots. A certificate recursively exhausts the legal identifications that can destroy a displayed path.

The arbitrary-host problem for degrees at least six remains open. Kuang and Wang prove the exact bound for canonically coloured Cayley digraphs above an absolute degree threshold. The degree-five proof uses no Cayley structure or lower bound on the order of the host.

- [Degree-five statements and directed-graph formulation](../../Blueprint/D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.md)
- [Table and merge-tree soundness](../../Blueprint/D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.md)
