---
bibkey: barreseelderharrissimpson2026flatfubini
authors: Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson
year: 2026
title: Enumerating flat Fubini rankings
doi: 10.26493/2590-9770.1883.9e1
url: https://adam-journal.eu/index.php/ADAM/article/download/1883/1715
claim: "Section 6, items (5) and (6), asks for fixed-content run bounds under weak and strict ascents, with strictly increasing run leaders in both cases."
strata_touched:
  - D5/S0/Asymptotics/WeightedProbability/FiniteInclusionExclusion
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

## Minimum-rank multiplicities

Section 6, item (8), asks for counts by the multiplicity of rank 1 in the four flattening conventions. Theorems 3.6 and 5.1 give fixed-reduced-content counts for the two conventions with weak leaders.

ArXiv v1 is dated 8 April 2025. The journal’s public accepted manuscript records receipt on 12 May 2025 and acceptance on 6 May 2026. [Versioned preprint](https://arxiv.org/abs/2504.06466v1) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [DOI 10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1)

### Exact question and conventions

Section 6, item (8), asks how many Fubini rankings with exactly $j$ ones exist under the various flattened definitions. In §2, the authors independently choose strict or weak ascent inside maximal runs and strict or weak increase between successive run leaders. They call the combinations strict–strict, strict–weak, weak–strict and weak–weak *flat runs*, *wflat runs*, *flat wruns* and *wflat wruns*, respectively. Lemma 3.4 encodes the rankings by their reduced contents on a consecutive alphabet. [ArXiv v1, §§2–3 and §6(8)](https://arxiv.org/pdf/2504.06466v1#page=18) · [Accepted manuscript, §§2–3 and §6(8)](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=23)

Theorems 3.6 and 5.1 give fixed-reduced-content counts for weak leaders with weak and strict runs respectively. Summing over reduced contents with first part $j$ already answers those two cases. Theorem 4.2 gives the fixed-content existence criterion for strict runs and strict leaders. Conjecture 4.3 and Table 2 concern total length enumeration for that convention. Section 5.2 gives the one-run count and a run bound for weak runs with strict leaders. [ArXiv v1, §§3–5](https://arxiv.org/pdf/2504.06466v1) · [Accepted manuscript, §§3–5](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)

An earlier public manuscript gives the strict-run, strict-leader enumeration and the shift in the product series of Conjecture 4.3. The dossier gives the four scalar products by one run-leader argument and records the scope of the earlier answers. [Earlier manuscript, §§2–3](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex) · [Written proof](../../Problems/barrese-elder-harris-simpson-2025-minimum-multiplicity.md) · [Issue #37725](https://github.com/the-omega-institute/trureturing/issues/37725)
