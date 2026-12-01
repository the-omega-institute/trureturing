---
bibkey: barrese2025enumerating
authors: Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson
year: 2025
title: "Enumerating Flat Fubini Rankings"
doi: 10.26493/2590-9770.1883.9e1
url: https://arxiv.org/abs/2504.06466v1
claim: "Section 4.1 poses the total-count generating function in Conjecture 4.3 and the odd maximal-run formula in Conjecture 4.4 for strictly flattened competition rankings."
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

## Earlier solution to Conjecture 4.4

Barrese, Elder, Harris and Simpson posed the odd maximal-run question. The anonymous-byline manuscript *Run polynomials of strictly flattened Fubini rankings*, published in the repository of GitHub account `xieboyan1` on 26 November 2026, proves the corrected formula and its occupied-rank refinement for odd lengths $2j+1$ with $j\geq1$. The proof uses Gessel and Stanley’s unsigned first-kind Stirling diagonal and second-order Eulerian numerator. The corrected count uses run index $j+1$ and Eulerian row $j$. The manuscript’s refinement counts occupied ranks after deleting the unique initial minimum. The singleton supplies the $j=0$ case. [Pinned manuscript, “The extremal odd lengths”](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex#L597-L626) · [Issue disclosure](https://github.com/the-omega-institute/trureturing/issues/37710#issuecomment-7316211768)
