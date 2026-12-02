---
bibkey: barreseelderharrissimpson2026flatfubini
authors: Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson
year: 2026
title: Enumerating flat Fubini rankings
doi: 10.26493/2590-9770.1883.9e1
url: https://adam-journal.eu/index.php/ADAM/article/download/1883/1715
claim: "Section 6, items (5) and (6), asks for fixed-content run bounds under weak and strict ascents, with strictly increasing run leaders in both cases."
strata_touched:
  - D5/S1/Recurrence/Algebraic/KurkovNestedStirlingIdentity
license: citation-only
triage: anchor
---

# Enumerating flat Fubini rankings

Kenny Barrese, Jennifer Elder, Pamela E. Harris and Anthony Simpson,
*Enumerating flat Fubini rankings*, *The Art of Discrete and Applied
Mathematics*, accepted manuscript. The masthead records acceptance on
6 May 2026. The accepted PDF SHA-256 is
`fcb4e708740b2eb1f83386816317d8c9ddfbefb6b316999288592a5aad4fc016`.
[Publisher PDF](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715) · [DOI](https://doi.org/10.26493/2590-9770.1883.9e1) · [arXiv:2504.06466v1](https://arxiv.org/abs/2504.06466v1)

## Verified locators

- Section 2, accepted pp. 4–5, defines the reduced content of a ranking by deleting zero multiplicities. Flattened means that the leaders of successive runs increase strictly. The convention for adjacent ties follows the specified weak or strict ascents. [Accepted manuscript, §2](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=5)
- Section 6, accepted p. 23 and arXiv v1 p. 18, item (5), asks for the upper bound under weak ascents. Lemmas 5.3 and 5.4 give the unique one-run arrangement and the support-size bound. The fixed-content maximum in Theorem 3.12 concerns weakly increasing leaders. [Accepted manuscript, item (5)](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=23) · [Weak-ascent dossier](../../Problems/barrese-elder-harris-simpson-fixed-content-weak-ascents.md)
- Section 6, accepted p. 23 and arXiv v1 p. 18, item (6), asks for both bounds under strict ascents. Example 4.1 has a tie at a junction, and Theorem 4.2 characterizes admissible reduced content by $a_i\le i$. Lemma 5.2 attains the lower bound $\max_i a_i$ in the class that allows equal leaders. [Accepted manuscript, item (6)](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=23) · [Strict-ascent dossier](../../Problems/barrese-elder-harris-simpson-fixed-content-strict-ascents.md)

## Maximum insertion and the Table 2 enumeration

Section 4.1 asks for the full enumeration by length and strict-ascent runs shown in Table 2 and states the total-count and odd maximal-run conjectures.

### Verified locators

The title, authors, and year come from arXiv v1, posted 8 April 2025. The journal's public accepted manuscript records receipt on 12 May 2025 and acceptance on 6 May 2026. The journal placed it in its *Accepted Manuscripts* issue on 25 May 2026. [Versioned preprint](https://arxiv.org/abs/2504.06466v1) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [DOI 10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1)

Both versions introduce Conjecture 4.4 with the last nonzero entries in odd rows of Table 2. The displayed formula uses run index $j-1$ and Eulerian row $2j+1$. It appears as equation (2) in arXiv v1 and as equation (4.1) in the accepted manuscript. Both versions repeat it in §6. The accepted manuscript specifies the observed range $n\leq10$, $k\leq5$. [arXiv v1, §4.1, p. 14](https://arxiv.org/pdf/2504.06466v1#page=14) · [Accepted manuscript, §4.1, pp. 18–19](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=19)

The rankings allow ties and record ranks with gaps determined by class sizes. For both conjectures, the runs are maximal contiguous strict ascents and their starting entries strictly increase. Lemma 3.4 passes to words on consecutive ranks by reduced content. Conjecture 4.3 concerns totals by length and Conjecture 4.4 concerns the odd extremal run count. [Accepted manuscript, Lemma 3.4](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=8) · [Conjecture 4.3 issue](https://github.com/the-omega-institute/trureturing/issues/37567) · [Conjecture 4.4 issue](https://github.com/the-omega-institute/trureturing/issues/37710)

### Prior solution of the Table 2 enumeration

The unsigned public manuscript *Run polynomials of strictly flattened Fubini rankings*, posted under the GitHub account `xieboyan1` on November 26, 2026, already gives the full enumeration requested in §4.1, including every entry of Table 2. Its fixed-alphabet product and binomial inversion count all positive lengths and run counts, refined by occupied ranks. Summing over occupied ranks gives $`s(n,k)`$, and its later section on length rows also gives auxiliary and scalar recurrences for entire rows. [Pinned coefficient formula and proof](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex#L37-L77) · [Pinned length-row recurrences](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex#L258-L285)

The accompanying Lean 4.19 development supplies the suffix-minimum block bijection, the finite-alphabet product and its word interpretation, the literal fixed-content count, the length-row support, and the auxiliary-variable row recurrence. The manuscript supplies the support inversion and scalar recurrence. [Pinned Lean 4.19 source](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/tree/3ea72b8faa21200ed178b328ed83138dc21c9416/lean) · [Supplied Lean verification log](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/lean/verification.txt) · [Maximum-insertion dossier](../../Problems/barrese-elder-harris-simpson-2025-run-distribution.md) · [Issue #37711](https://github.com/the-omega-institute/trureturing/issues/37711)
