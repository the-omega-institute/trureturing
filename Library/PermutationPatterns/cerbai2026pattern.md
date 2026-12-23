---
bibkey: cerbai2026pattern
authors: Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab
year: 2026
title: Pattern-avoiding Cayley permutations via combinatorial species
doi: null
url: https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf
claim: "Theorem 7.2 proves the species identity for the derivative of primitive Cayley words and the square of the Cayley species. Page 292 asks for a direct bijection. Conjecture 7.4 is a separate weighted scalar identity."
strata_touched:
  - D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions
license: citation-only
triage: anchor
---

# Cerbai, Claesson, Ernst and Golab on primitive Cayley words

## Verified locator

The published article defines pattern occurrences in §4 and states Conjecture 8.8 in §8, p. 296. [Journal PDF](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf)

*Australasian Journal of Combinatorics* **94**(2), 267–299 (2026). Section 2 defines the linear-order species operations. Section 3 identifies packed words with ballots, whose ordered nonempty blocks are the letter fibers. Section 7 defines the primitive words on p. 288. Theorem 7.2 on p. 290 uses the virtual inverse of the set species and its composition with ballots. The authors ask for a direct bijection on p. 292, followed by the separate scalar Conjecture 7.4 on p. 293. The v1 preprint has Theorem 7.2 on p. 21 and the request on p. 25. [Journal PDF](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf) · [Preprint v1](https://arxiv.org/pdf/2407.19583v1) · [Direct constructions](../../Problems/cerbai-et-al-2026-primitive-cayley-bijection.md)

## Classical antecedents

Helmut Prodinger, *On the Number of Fibonacci Partitions of a Set*, *Fibonacci Quarterly* **19**(5), 463–465 (1981), prints both directions of F. J. Urbanek's bijection between nonconsecutive partitions and ordinary partitions. The construction deletes the maximum and moves the other members of that block into their successors' blocks. Audace A. Munagi reproduces it with the alternating-position rule in §2. Ahlbach, Usatine and Pippenger, *Barred Preferential Arrangements*, identify a one-bar ordered partition with two preferential arrangements on complementary label sets, including bars at the ends. Keeping the order of the surviving blocks and marking the rank of the deleted block gives the classical lift in the dossier. [Prodinger, p. 464](https://www.fq.math.ca/Scanned/19-5/prodinger.pdf#page=2) · [Munagi, p. 145](https://www.fq.math.ca/Papers1/55-5/Munagi.pdf#page=2) · [Barred Preferential Arrangements, §§1 and 3](https://doi.org/10.37236/2482)

## Related literature and priority

OEIS A005649 records the shifted primitive count, exponential self-convolution and Stirling sum. The archived *Weighted fixed points of Cayley permutations* v1.1.0-candidate gives a proof for Conjecture 7.4 and the classical one-bar cut. Its attached scripts check enumerations, formulas and archive integrity. The primitive inputs enter that proof through aggregate counts. [OEIS A005649](https://oeis.org/search?q=id:A005649&fmt=text) · [Versioned archive](https://doi.org/10.5281/zenodo.23314214) · [Pinned paper](https://github.com/ipitchford/cayley-weighted-fixed-points/blob/5d271cc7af9d37f23e40049be88ecca12ba9e3a5/paper.tex)

MathDB #364116 indexes the scalar conjecture and repeats the authors' bijection remark. The three following entries concern other conjectures. The nearby papers on simple Cayley permutations, finiteness and Hertzsprung patterns concern constant-run contraction, intervals and primitive cluster enumeration. An exact-term GitHub search located the coordinating issue containing the same slot proposal. Within the checked texts and code, the source review found neither an earlier standalone presentation of the ordered lift in CCEG's notation nor an earlier publication of the slot map. The review had incomplete citation-graph access, with HTTP 429 on the OpenAlex citing-works and Semantic Scholar citation endpoints. Priority for the slot map remains unassigned. [MathDB #364116](https://mathdb.com/p/364116) · [#364117](https://mathdb.com/p/364117) · [#364118](https://mathdb.com/p/364118) · [#364119](https://mathdb.com/p/364119) · [Simple Cayley permutations](https://arxiv.org/pdf/2609.19078v2) · [Finiteness theorems](https://arxiv.org/pdf/2610.30484v2) · [Hertzsprung patterns](https://akc.is/papers/054-Hertzsprung-patterns-in-Cayley-permutations.pdf) · [Coordinating issue](https://github.com/the-omega-institute/trureturing/issues/37754)

## Conjecture 8.8 and equal-maximum avoidance

Section 4, p. 280, defines pattern occurrences by strictly increasing positions. Section 8, p. 293, distinguishes length from the exact host maximum. Conjecture 8.8 on p. 296 compares avoidance counts for equal-length patterns ordered by their maxima. The display leaves the length argument implicit. The equal-maximum patterns 1122 and 1112 reverse the inequality for hosts of length five, both at exact maximum three and after summing all maxima. The two readings and their quantifiers are stated in the [problem dossier](../../Problems/cerbai-et-al-2026-cayley-maximum-avoidance.md). [Section 4](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=14) · [Section 8](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=30)

The source paper already gives an unequal pair of avoidance totals for patterns of the same maximum in §4. For 1122 and 1112 specifically, the published ordinary-word table gives 2915 and 2935 avoiders among length-five words on a five-letter alphabet. By Lemma 8.2, choosing the used letters transforms the counts for surjective words into those ordinary-word counts. The exact-maximum-three counts are 135 and 137, and their unrestricted totals are 520 and 522. The formal proof certifies these finite counts independently. [Jelínek–Mansour](https://doi.org/10.37236/147) · [Enumeration table](https://math.haifa.ac.il/toufik/enumerative/tablewords456.html) · [Lemma 8.2](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=28)
