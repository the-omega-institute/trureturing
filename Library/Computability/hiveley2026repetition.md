---
bibkey: hiveley2026repetition
authors: Aurora Hiveley
year: 2026
title: Repetition in Permutation Wordle
doi: 10.47443/dml.2026.112
url: https://www.dmlett.com/archive/v17/DML26_v17_pp93-100.pdf#page=8
claim: "Section 4 conjectures that at every length n >= 4, CSL has strictly more offending permutations than any other fixed inductive strategy of that length."
strata_touched:
  - D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation
license: CC-BY-4.0
triage: anchor
---

# Repetition in Permutation Wordle

## Verified locator

Aurora Hiveley, *Repetition in Permutation Wordle*, Discrete Math. Lett. 17 (2026), 93–100. DOI 10.47443/dml.2026.112.

Section 4, p. 100, contains the strict count comparison and gives four as the CSL count at length four. [Journal PDF](https://www.dmlett.com/archive/v17/DML26_v17_pp93-100.pdf#page=8)

## Source semantics

Sections 1 and 2 specify the identity first guess, permanent locking of correct entries, derangement components for moving wrong entries, and right shifts at all smaller sizes in an inductive strategy. The notation \([2,3,\ldots,n,1]\) sends each item to the next available position in cyclic order. On an entirely wrong identity guess, the next guess is the inverse of the top component. CSL has top component \([n,1,2,\ldots,n-1]\) and rightward shifts at smaller sizes.

Section 2 calls a secret offending when it yields the same incorrect entry at the same position at two distinct guess times. Section 4 compares the number of offending secret permutations for CSL with the count for each other fixed inductive strategy of the same length. The count for CSL and for the competitor with top component \((12)(34)\) is four at length four. [Problem dossier](../../Problems/hiveley-2026-strict-offending-permutations.md)
