---
bibkey: ferrerimartinez2026parkingpatterns
authors: Melanie Ferreri and Lucy Martinez
year: 2026
title: "Pattern avoidance classes of parking permutations with fixed lucky sets"
doi: 10.48550/arXiv.2611.07267
url: https://arxiv.org/abs/2611.07267v1
claim: "Section 5 asks for the count of pattern-avoiding parking outcomes with an arbitrary lucky set and a specified pattern."
strata_touched:
  - D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount
license: citation-only
triage: anchor
---

# Ferreri and Martinez on parking outcomes

## Verified locator

DOI: 10.48550/arXiv.2611.07267

URL: https://arxiv.org/abs/2611.07267v1

Definition 3.1 on p. 3 specifies the first entry, the descent bottoms and
classical pattern avoidance. Section 5 on p. 21 asks for the count with
arbitrary lucky set and pattern. The paper's enumerations use the first
(k) cars as the lucky set and treat selected patterns of length three.
[Definition 3.1](https://arxiv.org/html/2611.07267v1#S3.Thmtheorem1) ·
[Section 5](https://arxiv.org/html/2611.07267v1#S5.p2)

## Related results

Harris and Martinez's Theorem 2.3 gives the lucky-outcome characterization.
Ferreri, Harris, Martinez, and Swartz's Theorem 2.2 gives the unrestricted
arbitrary-set outcome count and the increasing-block decomposition.
Burstein's descent matchings and the last-entry preserving map in Theorem
1 give partial overlap for patterns (132,213,231) after reversal. The
terminal-entry membership test accompanies the descent-top filter.
Greedy subsequence matching is standard. The recurrence uses that rule
on the suffixes from the lexicographic pattern test and keeps the first
occurrence schedule in the same state. [Harris–Martinez](https://arxiv.org/pdf/2410.08057v2) ·
[Ferreri et al.](https://arxiv.org/pdf/2508.13917v2) ·
[Burstein, Theorems 1 and 3](https://arxiv.org/pdf/2306.08065v6) ·
[Bille–Gørtz–Skjoldjensen, subsequence automata](https://arxiv.org/abs/1510.08748)

The associated formal result gives an exact recurrence for one arbitrary
classical pattern and an arbitrary lucky set. The theorem counts
permutations belonging to the class in Definition 3.1. Its scope
includes the zero-length conventions stated in the dossier.
[Problem dossier](../../Problems/ferreri-martinez-2026-arbitrary-lucky-set-pattern-count.md)
