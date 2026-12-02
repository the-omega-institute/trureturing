---
bibkey: miyadera2026habit
authors: Ryohei Miyadera
year: 2026
title: "A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle"
doi: 10.48550/arXiv.2612.00079
url: https://arxiv.org/html/2612.00079v1#S8.Thmtheorem1
claim: Conjecture 8.1 asks whether every nonnegative nonzero surplus weight eventually makes pattern (1) optimal at each length with a nonzero marginal.
strata_touched:
  - D5/S1/Words/Forbidden/MiyaderaWeightedTeacher
license: CC-BY-4.0
triage: anchor
---

# A habit of a teacher

## Verified locator

Definition 2.1 excludes the contiguous factors TTT and FFF. Section 2.1
assigns a weight to each strictly positive signed surplus, and equation (2)
defines the signed coordinate marginal. Pattern (1) prescribes false guesses
at one-based positions 3 and $n-2$. Conjecture 8.1 in v1 proposes eventual
optimality for every nonnegative nonzero weight at lengths with a nonzero
marginal.
[Definition 2.1 and §2.1](https://arxiv.org/html/2612.00079v1#S2) ·
[Equation (2)](https://arxiv.org/html/2612.00079v1#S2.E2) ·
[Pattern (1)](https://arxiv.org/html/2612.00079v1#S1.E1) ·
[Conjecture 8.1](https://arxiv.org/html/2612.00079v1#S8.Thmtheorem1) ·
[DOI](https://doi.org/10.48550/arXiv.2612.00079) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Finite-state model

Section 7.1 encodes the two forbidden triples with four states recording
the last letter and the length of its current run. A transition either
extends a run of length one or starts a new run with the other letter.
The transfer matrix tracks signed surplus by weighting the appended letter. The refutation uses the same forbidden-factor language and bounds
its largest surplus by counting gaps between false letters.
[Section 7.1](https://arxiv.org/html/2612.00079v1#S7.SS1)
