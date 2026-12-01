---
bibkey: naimi2026swapping
authors: Ramin Naimi
year: 2026
title: Swapping Compatible Words
doi: 10.48550/arXiv.2610.31967
url: https://arxiv.org/html/2610.31967v2#S8.p1
claim: Section 8 asks whether adjacent compatibility, or equal self-border sets with constant directed forward-edge spectra, suffices for bijective cyclic replacement without extra occurrences. The same-position biconditional comes from the swap convention of Section 2.3.
strata_touched:
  - D5/S1/Words/Forbidden/NaimiCyclicWordReplacement
license: CC-BY-4.0
triage: anchor
---

# Swapping Compatible Words

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2610.31967
[arXiv v2, §8, opening paragraph](https://arxiv.org/html/2610.31967v2#S8.p1)

Ramin Naimi asks in the opening paragraph of §8 whether one can bijectively
replace each pattern by its successor in a cycle of at least three labels
without creating extra occurrences. Adjacent compatibility means equal
self-border sets and equal directed border sets in the two directions of
each consecutive pair. The alternative requires equal self-border sets
and a common directed border set along the forward edges. Both include
the closing edge. The equal self-border sets force a common length, and §8
leaves pattern distinctness unspecified. Section 2.1 uses a finite
alphabet, finite words and nonempty occurrence intervals. Applying the
two-pattern swap convention of §2.3 to this cycle gives the same-position
biconditional in equal-length hosts.
[v2, §8, p. 33](https://arxiv.org/pdf/2610.31967v2#page=33) ·
[§2.1](https://arxiv.org/html/2610.31967v2#S2.SS1) ·
[§2.3](https://arxiv.org/html/2610.31967v2#S2.SS3.p4.1) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Finite linear words

Neither proposed condition suffices, even when both hold. In the cycle `01, 34, 12, 56`,
each self-border set is `{0,2}` and every directed adjacent border set is
`{0}`. On host `012`, the required `34` at start 0 and `56` at start 1
demand `4` and `5` at output coordinate 1. The existing frozen refutation
of adjacent compatibility uses the earlier cycle `001, 002, 011, 021`
from #33746 on host `0021`. That cycle also satisfies the forward-edge condition.
[Problem dossier and proof](../../Problems/naimi-2026-cyclic-compatible-word-replacement.md) ·
[Earlier witness in #33746](https://github.com/the-omega-institute/trureturing/issues/33746) ·
[Frozen refutation in #33757](https://github.com/the-omega-institute/trureturing/pull/33757) ·
[Lean refutation](../../D5/S1/Words/Forbidden/NaimiCyclicWordReplacement.lean)

Fix a finite alphabet and at least three labels carrying pattern words of
common positive length, with repeated words allowed. A bijection on the
finite linear hosts of each length, including zero, exists with the following
rule exactly when the full directed border table is invariant under
simultaneous rotation of both labels. At every fitting start and for every
label, the input pattern occurs if and only if its successor occurs at the
same start in the output. This preserves absences as well as occurrences.
Windows are contiguous and have no wraparound. At lengths shorter than the
common pattern length there are no fitting starts, so the construction fixes
every host. For an all-empty cycle, the source's nonempty-interval convention
gives no occurrences at any length and the identity works separately.
The proof counts hosts with prescribed occurrences, uses inclusion–exclusion
to enforce every absence and matches lexicographic ranks among hosts with
the exact rotated record.
[Written characterization](../../Problems/naimi-2026-cyclic-compatible-word-replacement.md#characterization)

Theorem 28 gives an
affix-and-bridge involution for a compatible pair. Its domain is all finite
words when the pair has no dual tripartition, and the finite words allowing
coflips when it does. Example 3 shows why a swap can require changing letters
outside the original occurrence intervals.
[Theorem 28](https://arxiv.org/html/2610.31967v2#Thmtheorem28) ·
[Example 3](https://arxiv.org/html/2610.31967v2#Thmexample3)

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
