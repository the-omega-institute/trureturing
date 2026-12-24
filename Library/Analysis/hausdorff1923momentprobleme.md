---
bibkey: hausdorff1923momentprobleme
authors: Felix Hausdorff
year: 1923
title: Momentprobleme für ein endliches Intervall
doi: 10.1007/BF01175684
claim: A real sequence is the moment sequence of a finite measure on a compact interval exactly when, with the interval normalized to [0, 1], it is completely monotone. The measure is unique.
strata_touched:
  - D5/S3/Analysis/HausdorffMomentInterval
  - D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies
license: citation-only
triage: anchor
---

# The moment problem on a finite interval

Felix Hausdorff, *Mathematische Zeitschrift* **16** (1923), 220–248. The moment
problem on a finite interval is solvable exactly for the completely monotone
sequences, and its solution is unique. For the interval $[0,1]$ complete
monotonicity says that the functional sending $t^k$ to the $k$-th term is
nonnegative on every polynomial $t^{N-s}(1-t)^s$ with $s\le N$.

The formal statement uses the interval $[-1,1]$. The substitution $q=2t-1$ turns
$t^{N-s}(1-t)^s$ into $2^{-N}(1+q)^{N-s}(1-q)^s$, so nonnegativity of the weights
$\sum_{i\le N-s}\sum_{j\le s}\binom{N-s}{i}\binom{s}{j}(-1)^j m_{i+j}$ is the same
condition for the transported sequence. The Lean proof is written for this
repository. It takes a weak limit of discrete measures on a compact interval and
obtains uniqueness from uniform polynomial approximation. It does not
transcribe the proof in the paper.

## Locator

- DOI: https://doi.org/10.1007/BF01175684
- The publisher's record confirms author, title, volume, pages and year. The full
  text was not accessible, so no theorem number is given.
- W. Van Assche, *The impact of Stieltjes' work on continued fractions and
  orthogonal polynomials*, https://arxiv.org/abs/math/9307220, attributes to this
  paper the study of measures on a finite interval, and states that the problem
  is always determinate and that solvability is expressed by completely
  monotone sequences.
