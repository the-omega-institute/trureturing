---
bibkey: barrese2025enumerating
authors: Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson
year: 2025
title: "Enumerating Flat Fubini Rankings"
doi: 10.26493/2590-9770.1883.9e1
url: https://arxiv.org/abs/2504.06466v1
claim: "Section 4.1 asks for the full enumeration by length and strict-ascent runs shown in Table 2 and states the total-count and odd maximal-run conjectures."
strata_touched:
  - D5/S1/Recurrence/Algebraic/KurkovNestedStirlingIdentity
license: citation-only
triage: anchor
---

# Enumerating Flat Fubini Rankings

## Verified locators

The title, authors, and year come from arXiv v1, posted 8 April 2025. The journal's public accepted manuscript records receipt on 12 May 2025 and acceptance on 6 May 2026. The journal placed it in its *Accepted Manuscripts* issue on 25 May 2026. [Versioned preprint](https://arxiv.org/abs/2504.06466v1) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [DOI 10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1)

Both versions introduce Conjecture 4.4 with the last nonzero entries in odd rows of Table 2. The displayed formula uses run index $j-1$ and Eulerian row $2j+1$. It appears as equation (2) in arXiv v1 and as equation (4.1) in the accepted manuscript. Both versions repeat it in §6. The accepted manuscript specifies the observed range $n\leq10$, $k\leq5$. [arXiv v1, §4.1, p. 14](https://arxiv.org/pdf/2504.06466v1#page=14) · [Accepted manuscript, §4.1, pp. 18–19](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=19)

The rankings allow ties and record ranks with gaps determined by class sizes. For both conjectures, the runs are maximal contiguous strict ascents and their starting entries strictly increase. Lemma 3.4 passes to words on consecutive ranks by reduced content. Conjecture 4.3 concerns totals by length and Conjecture 4.4 concerns the odd extremal run count. [Accepted manuscript, Lemma 3.4](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=8) · [Conjecture 4.3 issue](https://github.com/the-omega-institute/trureturing/issues/37567) · [Conjecture 4.4 issue](https://github.com/the-omega-institute/trureturing/issues/37710)

## Prior solution of the Table 2 enumeration

The unsigned public manuscript *Run polynomials of strictly flattened Fubini rankings*, posted under the GitHub account `xieboyan1` on November 26, 2026, already gives the full enumeration requested in §4.1, including every entry of Table 2. Its fixed-alphabet product and binomial inversion count all positive lengths and run counts, refined by occupied ranks. Summing over occupied ranks gives $`s(n,k)`$, and its later section on length rows also gives auxiliary and scalar recurrences for entire rows. [Pinned coefficient formula and proof](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex#L37-L77) · [Pinned length-row recurrences](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex#L258-L285)

The accompanying Lean 4.19 development supplies the suffix-minimum block bijection, the finite-alphabet product and its word interpretation, the literal fixed-content count, the length-row support, and the auxiliary-variable row recurrence. The manuscript supplies the support inversion and scalar recurrence. [Pinned Lean 4.19 source](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/tree/3ea72b8faa21200ed178b328ed83138dc21c9416/lean) · [Supplied Lean verification log](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/lean/verification.txt) · [Maximum-insertion dossier](../../Problems/barrese-elder-harris-simpson-2025-run-distribution.md) · [Issue #37711](https://github.com/the-omega-institute/trureturing/issues/37711)
