---
bibkey: emdin2022parity
authors: Gregory Emdin, Alexander S. Kulikov, Ivan Mihajlin, Nikita Slezkin
year: 2022
title: CNF Encodings of Parity
doi: 10.4230/LIPIcs.MFCS.2022.47
url: https://arxiv.org/abs/2203.01082
claim: Every CNF encoding of the parity of n bits with auxiliary variables has at least 3n - 9 clauses; with s auxiliary variables it has at least a constant times (s + 1) 2^(n/(s+1)) / n clauses; about 4n clauses suffice.
strata_touched:
  - D5/S0/Computability/CNFEncodings/ParityClauseCount
license: citation-only
triage: anchor
---

# Clause counts for CNF encodings of parity

G. Emdin, A. S. Kulikov, I. Mihajlin, N. Slezkin, MFCS 2022, article 47;
text read: arXiv:2203.01082, version 3.

Section 2.3 defines a CNF encoding with auxiliary ("non-deterministic")
variables. Equation (1) in section 1.1 splits the input bits into blocks and
chains the blocks by auxiliary variables; with n - 1 of these it gives an
encoding with at most 4n clauses. Theorem 1 gives the lower bounds stated
above. Lemma 2 says that without auxiliary variables the least number of
clauses is 2^(n-1).

Section 3 calls a clause critical for (x, y, i) when the flip of the input bit
i falsifies it, for a satisfying pair (x, y). Section 3.1 counts, for a clause
with l input literals, at most l 2^(n-l) pairs (x, i) for which it is the chosen
critical clause. The idea goes back to Paturi, Pudlak and Zane, which the paper
cites for depth-3 circuits.

The paper states neither a table for small n nor the exact range of n in
which auxiliary variables do not help.

## Verified locator

DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.47
Source: https://arxiv.org/abs/2203.01082
