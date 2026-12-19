---
bibkey: lisunyang2026extremal
authors: Wei Li; Wensheng Sun; Yujun Yang
year: 2026
title: "Extremal problems for nonbacktracking Kemeny's constant"
doi: 10.48550/arXiv.2612.12817
url: https://arxiv.org/pdf/2612.12817v1#page=22
claim: "Section 6 asks for the maximizing connected simple graphs of prescribed order and minimum degree at least two for a fixed cyclomatic number greater than two."
strata_touched:
  - D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SourceMetric
  - D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal
license: citation-only
triage: anchor
---

# Directed-edge nonbacktracking Kemeny extremal problem

The source assumes a connected simple undirected graph with minimum degree at least two, excluding cycles. Section 2.1 uses first hitting times with zero diagonal. Equations (2.3) and (2.4), on printed page 5, give the transition on the two orientations of each edge and the uniform mean over both starting and target darts. Each legal step from (u,v) to (v,w) with w ≠ u has probability 1/(degree(v)−1). For admissible graphs this is also the uniform-target mean from any fixed dart.

Section 5 settles the bicyclic case. Section 6, printed page 22, asks the corresponding question for each fixed cyclomatic number greater than two. This delivery treats cyclomatic number exactly three, or m = n + 2. The source's remaining fixed-cyclomatic-number cases and its leading-asymptotics question remain open here.

The Lean source constructs the expanded-chain first-hit identity directly from the first-step equations, classifies the suppressed multigraphs and optimizes their length quadratic, then realizes and reconstructs the graphs. The §6 problem is the motivation for these new repo results. Its §2 definitions provide the metric convention.

## Verified locator

- DOI https://doi.org/10.48550/arXiv.2612.12817
- Versioned PDF https://arxiv.org/pdf/2612.12817v1#page=22
- §2.1, §2.2 equations (2.3)–(2.4), §5 and §6. The arXiv abstract record gives the authors and title and designates the nonexclusive distribution license. The versioned PDF contains the quoted §6 question.
