---
bibkey: gibbsmiceli2024rascal
authors: Amelia Gibbs and Brian K. Miceli
year: 2024
title: Two Combinatorial Interpretations of Rascal Numbers
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf
claim: "Theorem 19 counts binary words with bounded ascents by a truncated binomial sum. Conjecture 25 proposes a nonnegative correction to the generalized Rascal recurrence."
strata_touched:
  - D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal
license: citation-only
triage: anchor
---

# Gibbs and Miceli on the generalized Rascal recurrence

Amelia Gibbs and Brian K. Miceli posted [arXiv:2405.11045v1](https://arxiv.org/abs/2405.11045v1) on 17 May 2024.
The journal received the manuscript on 23 May 2024 and published the revised article on 12 November 2024
in *Journal of Integer Sequences*, volume 27, Article 24.8.2. The unnumbered conjecture following
Theorem 17 in the preprint became Conjecture 25 in the journal.

The generalized Rascal number counts binary words of length $n$ with $k$ ones and at most $j$ occurrences
of the adjacent pair $01$. The proof of journal Theorem 19 counts the words with exactly $r$ such pairs.
A word with $r$ ascents has $r$ nonempty runs of ones following zeros and $r$ nonempty runs of zeros
preceding ones, with an optional initial run of ones and an optional final run of zeros. Adding one to
each optional run length converts the two run-length constraints into positive compositions of $k+1$
and $n-k+1$, each into $r+1$ parts. Their product is
$\binom{k}{r}\binom{n-k}{r}$. Summing from $r=0$ to $j$ gives the closed form, with $r$ as the lower
index of each binomial coefficient where the display and proof print $i$.

Conjecture 25 concerns adjacent entries at a fixed cutoff. Its denominator is a positive Rascal number
for $1\le k<n$ and $j\ge0$. For $n\ge2$ and $j\ge0$ it is zero at $k=0,n$ under the paper's zero extension, so the quotient is undefined there throughout the printed range $j\ge1$. The endpoint statement uses the
cross-multiplied identity, where the correction is zero. This recurrence is distinct from the
Gregory–Kronholm–White row-sum conjecture settled in Gibbs and Miceli's Corollary 21.

## Verified locator

https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf

- Journal §5, Theorem 19 and proof, p. 16, for the binomial sum and its binary-word interpretation.
- Journal §5, Conjecture 25, p. 20, for the proposed recurrence and its printed domain.
- Journal colophon, p. 21, for the publication history.
- Preprint v1 §4, p. 15, for the unnumbered recurrence conjecture and Theorem 18.
