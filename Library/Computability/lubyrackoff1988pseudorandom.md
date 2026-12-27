---
bibkey: lubyrackoff1988pseudorandom
authors: Michael Luby; Charles Rackoff
year: 1988
title: "How to Construct Pseudorandom Permutations from Pseudorandom Functions"
doi: 10.1137/0217022
url: https://doi.org/10.1137/0217022
claim: A round function F turns a pair (L, R) of bit strings into (R, L xor F(R)), which is a permutation of the pairs for every F.
strata_touched:
  - D5/S3/ObserverMemory/FeistelCells/Indistinguishability
license: citation-only
triage: anchor
---

# The Feistel round as a permutation

M. Luby and C. Rackoff, SIAM Journal on Computing 17(2) (1988), 373-386.

The article builds permutations of pairs of bit strings from arbitrary functions
by rounds of the form (L, R) to (R, L xor F(R)). This is the round of Feistel
networks. The Feistel cell of the module listed above makes one such round per
tick over an abelian group, with an input letter added and with a round function
that is selected by a private word. The article does not consider this machine.

## Verified locator

DOI: https://doi.org/10.1137/0217022
