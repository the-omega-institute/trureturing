---
bibkey: bandlow2002schroder
authors: Jason Bandlow, Eric S. Egge, Kendra Killpatrick
year: 2002
title: A Weight-Preserving Bijection Between Schröder Paths and Schröder Permutations
doi: 10.1007/s000260200000
url: https://ericegge.net/papers/schroderperm.pdf
claim: The number of Schröder paths follows by choosing positions for diagonal steps in Dyck paths.
strata_touched:
  - D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration
license: citation-only
triage: anchor
---

# The Schröder path count by diagonal steps

Section 2 counts paths by the number of diagonal steps. If the path has
size `n` and removing the diagonals gives a Dyck word of semilength `k`,
there are `n - k` diagonal steps and `n + k` total steps. The Dyck word
has Catalan count and its `2k` positions can be chosen independently.

The Lean development proves this correspondence and also gives a
label-preserving bijection to the existing generating tree.

## Verified locator

- DOI: https://doi.org/10.1007/s000260200000
- Author's copy: https://ericegge.net/papers/schroderperm.pdf
- Section 2: https://ericegge.net/papers/schroderperm.pdf#page=4
