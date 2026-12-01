---
bibkey: naimi2026swapping
authors: Ramin Naimi
year: 2026
title: Swapping Compatible Words
doi: 10.48550/arXiv.2610.31967
url: https://arxiv.org/html/2610.31967v2#S8.p1
claim: Section 8 asks whether adjacent compatibility suffices for bijective cyclic replacement of all pattern occurrences at their original positions.
strata_touched:
  - D5/S1/Words/Forbidden/NaimiCyclicWordReplacement
license: CC-BY-4.0
triage: anchor
---

# Swapping Compatible Words

## Verified locator

Ramin Naimi asks in the opening paragraph of §8 whether a cycle of
adjacent-compatible patterns can be substituted at every original start in
any given word without adding occurrences. He also proposes equal self-border
sets and a constant directed border set along the forward edges. Section 2.1
uses a finite alphabet, finite words and nonempty occurrence intervals.
Section 2.3 defines the two-pattern swap by a same-position biconditional
for equal-length hosts. [DOI](https://doi.org/10.48550/arXiv.2610.31967) ·
[v2, §8, p. 33](https://arxiv.org/pdf/2610.31967v2#page=33) ·
[§2.1](https://arxiv.org/html/2610.31967v2#S2.SS1) ·
[§2.3](https://arxiv.org/html/2610.31967v2#S2.SS3.p4.1) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Finite linear words

Both proposed conditions fail, even together. In the cycle `01, 34, 12, 56`,
each self-border set is `{0,2}` and every directed adjacent border set is
`{0}`. On host `012`, the required `34` at start 0 and `56` at start 1
demand `4` and `5` at output coordinate 1. The existing frozen refutation
of adjacent compatibility uses the separate cycle `001, 002, 011, 021`
and host `0021`, which also satisfy the forward-edge condition.
[Problem dossier and proof](../../Problems/naimi-2026-cyclic-compatible-word-replacement.md) ·
[Existing Lean refutation](../../D5/S1/Words/Forbidden/NaimiCyclicWordReplacement.lean)

For finite linear hosts, a length-preserving positional bijection exists
exactly when the full directed border table is invariant under simultaneous
rotation of both labels. The proof counts hosts with prescribed occurrences,
uses inclusion–exclusion to enforce every absence and matches lexicographic
ranks among hosts with the exact rotated record. Theorem 28 gives an
affix-and-bridge involution for a compatible pair. Its domain is all finite
words when the pair has no dual tripartition, and the finite words allowing
coflips when it does. Example 3 shows why a swap can require changing letters
outside the original occurrence intervals.
[Written characterization](../../Problems/naimi-2026-cyclic-compatible-word-replacement.md#route) ·
[Theorem 28](https://arxiv.org/html/2610.31967v2#Thmtheorem28) ·
[Example 3](https://arxiv.org/pdf/2610.31967v2#page=5)

## Prior work

Guibas and Odlyzko use directed correlations for avoidance enumeration.
Goulden–Jackson marked-occurrence inversion and its multivariate extensions
give joint occurrence counts. Dwyer and Elizalde explicitly invert counts for
prescribed starts to counts for exact start sets on consecutive permutation
patterns. Carrigan, Hollars and Rowland document lexicographic pairing and
give a structural bijection for single-pattern avoidance under equality of
actual proper borders. The earlier project registration states the full
border-table criterion and its counting argument.
[Guibas–Odlyzko](https://doi.org/10.1016/0097-3165(81)90005-4) ·
[Goulden–Jackson](https://doi.org/10.1112/jlms/s2-20.3.567) ·
[Bassino et al.](https://dmtcs.episciences.org/en/articles/3543/download) ·
[Dwyer–Elizalde](https://arxiv.org/pdf/1801.08262) ·
[Carrigan–Hollars–Rowland](https://arxiv.org/pdf/2212.08959v2) ·
[Earlier project registration](https://github.com/the-omega-institute/trureturing/issues/33746)
