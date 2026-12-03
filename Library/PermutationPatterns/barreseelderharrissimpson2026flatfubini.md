---
bibkey: barreseelderharrissimpson2026flatfubini
authors: Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson
year: 2026
title: Enumerating flat Fubini rankings
doi: 10.26493/2590-9770.1883.9e1
url: https://adam-journal.eu/index.php/ADAM/article/download/1883/1715
claim: "Section 6, items (5) and (6), asks for fixed-content run bounds under weak and strict ascents, with strictly increasing run leaders in both cases."
strata_touched:
  - D5/S1/Recurrence/FiniteTransferSeries
  - D5/S0/Asymptotics/WeightedProbability/FiniteInclusionExclusion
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

## Fixed-content rearrangements and run counts

Section 6, item (7), asks for fixed-content rearrangements into other flattening conventions and refinement by runs. Theorems 3.6 and 5.1 give fixed-content counts for weak leaders and Theorem 4.2 characterizes admissible strict-baseline content.

ArXiv v1 is dated 8 April 2025. The journal's public accepted manuscript records receipt on 12 May 2025 and acceptance on 6 May 2026. The journal placed the manuscript in its *Accepted Manuscripts* issue on 25 May 2026. [Versioned preprint](https://arxiv.org/abs/2504.06466v1) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [DOI 10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1)

### Exact question and conventions

Section 6, item (7), asks for the number of rearrangements of content admitting a flattened Fubini ranking with strict-ascent runs that give another type of flattened ranking, including enumeration by number of runs. This is on p. 18 of arXiv v1 and p. 23 of the accepted manuscript. Section 2 gives four combinations of strict or weak monotonicity for maximal contiguous runs and for the successive leaders of those runs. Lemma 3.4 passes between competition ranks and packed words by reduced content. [ArXiv v1, §§2–3 and §6(7)](https://arxiv.org/pdf/2504.06466v1#page=18) · [Accepted manuscript, §§2–3 and §6(7)](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=23)

Theorems 3.6 and 5.1 give the fixed-content counts for weak leaders with weak and strict runs respectively. Theorem 4.2 characterizes content admitting strict leaders and strict runs. The accepted manuscript's Figure 1 identifies the mixed-class intersection with the strict baseline. The rank tuple $(1,4,2,2)$ belongs to both mixed classes and lies outside the strict baseline, at admissible reduced content $(1,2,1)$. Sections 4.1 and 5.2 pose related run-distribution questions and Section 6 collects further enumeration problems. [Accepted manuscript, pp. 6, 8–9, 17–20 and 23](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)

The earlier public manuscript *Run polynomials of strictly flattened Fubini rankings*, in the repository of GitHub account `xieboyan1`, already gives the strict-baseline fixed-content run marginal, as well as other strict-class enumeration results. The joint refinement of strict and weak runs on the same word, mixed-target differences and intersection calculation are supplied by the linked dossier, with literature overlap and limits documented there. [Pinned earlier manuscript](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex) · [Written proof](../../Problems/barrese-elder-harris-simpson-2025-fixed-content-rearrangements.md) · [Issue #37742](https://github.com/the-omega-institute/trureturing/issues/37742)

## Minimum-rank multiplicities

Section 6, item (8), asks for counts by the multiplicity of rank 1 in the four flattening conventions. Theorems 3.6 and 5.1 give fixed-reduced-content counts for the two conventions with weak leaders.

ArXiv v1 is dated 8 April 2025. The journal’s public accepted manuscript records receipt on 12 May 2025 and acceptance on 6 May 2026. [Versioned preprint](https://arxiv.org/abs/2504.06466v1) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [DOI 10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1)

### Exact question and conventions

Section 6, item (8), asks how many Fubini rankings with exactly $j$ ones exist under the various flattened definitions. In §2, the authors independently choose strict or weak ascent inside maximal runs and strict or weak increase between successive run leaders. They call the combinations strict–strict, strict–weak, weak–strict and weak–weak *flat runs*, *wflat runs*, *flat wruns* and *wflat wruns*, respectively. Lemma 3.4 encodes the rankings by their reduced contents on a consecutive alphabet. [ArXiv v1, §§2–3 and §6(8)](https://arxiv.org/pdf/2504.06466v1#page=18) · [Accepted manuscript, §§2–3 and §6(8)](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=23)

Theorems 3.6 and 5.1 give fixed-reduced-content counts for weak leaders with weak and strict runs respectively. Summing over reduced contents with first part $j$ already answers those two cases. Theorem 4.2 gives the fixed-content existence criterion for strict runs and strict leaders. Conjecture 4.3 and Table 2 concern total length enumeration for that convention. Section 5.2 gives the one-run count and a run bound for weak runs with strict leaders. [ArXiv v1, §§3–5](https://arxiv.org/pdf/2504.06466v1) · [Accepted manuscript, §§3–5](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)

An earlier public manuscript gives the strict-run, strict-leader enumeration and the shift in the product series of Conjecture 4.3. The dossier gives the four scalar products by one run-leader argument and records the scope of the earlier answers. [Earlier manuscript, §§2–3](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex) · [Written proof](../../Problems/barrese-elder-harris-simpson-2025-minimum-multiplicity.md) · [Issue #37725](https://github.com/the-omega-institute/trureturing/issues/37725)

## Odd maximal-run counts

Section 4.1 poses the total-count generating function in Conjecture 4.3 and the odd maximal-run formula in Conjecture 4.4 for strictly flattened competition rankings.

### Verified locators

The title, authors, and year come from arXiv v1, posted 8 April 2025. The journal's public accepted manuscript records receipt on 12 May 2025 and acceptance on 6 May 2026. The journal placed it in its *Accepted Manuscripts* issue on 25 May 2026. [Versioned preprint](https://arxiv.org/abs/2504.06466v1) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [DOI 10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1)

Both versions introduce Conjecture 4.4 with the last nonzero entries in odd rows of Table 2. The displayed formula uses run index $j-1$ and Eulerian row $2j+1$. It appears as equation (2) in arXiv v1 and as equation (4.1) in the accepted manuscript. Both versions repeat it in §6. The accepted manuscript specifies the observed range $n\leq10$, $k\leq5$. [arXiv v1, §4.1, p. 14](https://arxiv.org/pdf/2504.06466v1#page=14) · [Accepted manuscript, §4.1, pp. 18–19](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=19)

The rankings allow ties and record ranks with gaps determined by class sizes. For both conjectures, the runs are maximal contiguous strict ascents and their starting entries strictly increase. Lemma 3.4 passes to words on consecutive ranks by reduced content. Conjecture 4.3 concerns totals by length and Conjecture 4.4 concerns the odd extremal run count. [Accepted manuscript, Lemma 3.4](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=8) · [Conjecture 4.3 issue](https://github.com/the-omega-institute/trureturing/issues/37567) · [Conjecture 4.4 issue](https://github.com/the-omega-institute/trureturing/issues/37710)

### Earlier solution to Conjecture 4.4

Barrese, Elder, Harris and Simpson posed the odd maximal-run question. The anonymous-byline manuscript *Run polynomials of strictly flattened Fubini rankings*, published in the repository of GitHub account `xieboyan1` on 26 November 2026, proves the corrected formula and its occupied-rank refinement for odd lengths $2j+1$ with $j\geq1$. The proof uses Gessel and Stanley’s unsigned first-kind Stirling diagonal and second-order Eulerian numerator. The corrected count uses run index $j+1$ and Eulerian row $j$. The manuscript’s refinement counts occupied ranks after deleting the unique initial minimum. The singleton supplies the $j=0$ case. [Pinned manuscript, “The extremal odd lengths”](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex#L597-L626) · [Issue disclosure](https://github.com/the-omega-institute/trureturing/issues/37710#issuecomment-7316211768)

## Maximum insertion and the Table 2 enumeration

Section 4.1 asks for the full enumeration by length and strict-ascent runs shown in Table 2 and states the total-count and odd maximal-run conjectures.

### Verified locators

The title, authors, and year come from arXiv v1, posted 8 April 2025. The journal's public accepted manuscript records receipt on 12 May 2025 and acceptance on 6 May 2026. The journal placed it in its *Accepted Manuscripts* issue on 25 May 2026. [Versioned preprint](https://arxiv.org/abs/2504.06466v1) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [DOI 10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1)

Both versions introduce Conjecture 4.4 with the last nonzero entries in odd rows of Table 2. The displayed formula uses run index $j-1$ and Eulerian row $2j+1$. It appears as equation (2) in arXiv v1 and as equation (4.1) in the accepted manuscript. Both versions repeat it in §6. The accepted manuscript specifies the observed range $n\leq10$, $k\leq5$. [arXiv v1, §4.1, p. 14](https://arxiv.org/pdf/2504.06466v1#page=14) · [Accepted manuscript, §4.1, pp. 18–19](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=19)

The rankings allow ties and record ranks with gaps determined by class sizes. For both conjectures, the runs are maximal contiguous strict ascents and their starting entries strictly increase. Lemma 3.4 passes to words on consecutive ranks by reduced content. Conjecture 4.3 concerns totals by length and Conjecture 4.4 concerns the odd extremal run count. [Accepted manuscript, Lemma 3.4](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=8) · [Conjecture 4.3 issue](https://github.com/the-omega-institute/trureturing/issues/37567) · [Conjecture 4.4 issue](https://github.com/the-omega-institute/trureturing/issues/37710)

### Prior solution of the Table 2 enumeration

The unsigned public manuscript *Run polynomials of strictly flattened Fubini rankings*, posted under the GitHub account `xieboyan1` on November 26, 2026, already gives the full enumeration requested in §4.1, including every entry of Table 2. Its fixed-alphabet product and binomial inversion count all positive lengths and run counts, refined by occupied ranks. Summing over occupied ranks gives $`s(n,k)`$, and its later section on length rows also gives auxiliary and scalar recurrences for entire rows. [Pinned coefficient formula and proof](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex#L37-L77) · [Pinned length-row recurrences](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex#L258-L285)

The accompanying Lean 4.19 development supplies the suffix-minimum block bijection, the finite-alphabet product and its word interpretation, the literal fixed-content count, the length-row support, and the auxiliary-variable row recurrence. The manuscript supplies the support inversion and scalar recurrence. [Pinned Lean 4.19 source](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/tree/3ea72b8faa21200ed178b328ed83138dc21c9416/lean) · [Supplied Lean verification log](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/lean/verification.txt) · [Maximum-insertion dossier](../../Problems/barrese-elder-harris-simpson-2025-run-distribution.md) · [Issue #37711](https://github.com/the-omega-institute/trureturing/issues/37711)
