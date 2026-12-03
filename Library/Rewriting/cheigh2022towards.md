---
bibkey: cheigh2022towards
authors: Justin Cheigh and Guilherme Zeus Dantas e Moura and Ryan Jeong and Jacob Lehmann Duke and Wyatt Milgrim and Steven J. Miller and Prakod Ngamlamai
year: 2022
title: Towards the Gaussianity of Random Zeckendorf Games
doi: 10.48550/arXiv.2210.11038
claim: A uniform summable strong-mixing bound on the split indicators of the random Zeckendorf game would yield a Gaussian limit for the game length.
strata_touched:
  - D5/S1/Digit/Carry
  - D5/S0/Rewriting/NewmanConfluence
  - D5/S0/Asymptotics/WeightedProbability/BinomialMomentIdentity
  - D5/S0/Asymptotics/WeightedProbability/SecondMomentCoherence
license: citation-only
triage: anchor
---

# Towards the Gaussianity of Random Zeckendorf Games

Cheigh and coauthors study the number of moves in the random Zeckendorf game.
Their Conjecture 1.7 asserts a Gaussian limit with expectation and variance
approximately `0.215N`. The paper proves Gaussianity only on certain partition
components and states that extending it to the whole space is unclear; its open
section converts that obstacle into Question 6.5, asking for a uniform summable
strong-mixing bound, and the stronger pointwise Question 6.6. An affirmative
answer to Question 6.5 yields the conjecture through a mixing central limit
theorem.

This note is the literature anchor for the problem candidate
`Problems/random-zeckendorf-game-gaussianity.md`.

## Exponential fairness for locally uniform Bergman games

Cheigh and coauthors ask in Conjecture 6.1 whether the
last mover is asymptotically fair under each of two random
Bergman game laws. Under the locally uniform law, from
\(N\) chips in one bin, the winning probabilities are
\(1/2+O(e^{-cN})\) for an absolute \(c>0\).
The bound also holds in the presence of arbitrary finite
background chips. The uniform law on complete ordered
histories remains open.
[Conjecture 6.1](https://arxiv.org/html/2210.11038v1#S6.SS1)

Write \(C_i\) for the combine from \(i-2,i-1\) to \(i\)
and \(S_i\) for the split from \(i\) to \(i-2,i+1\).
With at least five chips at zero, the words
\((S_0,S_0,C_2)\) and \((S_0,S_0,S_1,C_1)\) give the
same state and have lengths of opposite parity. The
finite attempt construction draws uniformly from an
alphabet containing all reachable move types and idle
letters. Ignoring illegal and idle attempts gives exactly
the locally uniform law. Put an idle letter at the end of
the shorter word so that the two words occupy the same
number of protected slots. Attempts outside the protected
bins have the same evolution for both choices.

The starting stock in bin zero persists through a linear
number of attempt blocks except on an exponentially small
event. Each block samples the two protected words with
equal probability bounded away from zero. Choices between
them leave the block boundary state unchanged. Conditional
on the information that does not reveal these choices, the
length is an offset plus a fair binomial random variable
of order at least a constant times \(N\), outside an
exponentially small event. This gives the parity bound,
a linear lower bound on length variance, and a maximal
atom bound \(O(N^{-1/2})\).
[Baily et al., game rules and termination](https://arxiv.org/html/2109.00117v4) · [Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1294)

## Search log

- 2026-08-18: Queried the arXiv Atom API for `id_list=2210.11038`. HTTP 200 with
  `totalResults=1`; the entry resolved to `http://arxiv.org/abs/2210.11038v1`,
  title *Towards the Gaussianity of Random Zeckendorf Games*, seven authors as
  recorded above, published 2022-10-20, primary category `math.CO`. The API
  reported no `arxiv:doi` and no `arxiv:journal_ref`, so the arXiv-assigned DOI
  is used.
- 2026-08-18: Issued `HEAD https://doi.org/10.48550/arXiv.2210.11038`, which
  returned HTTP 302 redirecting to `https://arxiv.org/abs/2210.11038`.

No literature search for a later resolution of Conjecture 1.7 or Questions
6.5/6.6 was performed; the open status recorded in the problem candidate is the
status stated in this arXiv version.

## Verified locator

- arXiv: https://arxiv.org/abs/2210.11038
- DOI: https://doi.org/10.48550/arXiv.2210.11038

## Entropy of uniform complete ordered histories

Let \(H_N\) count complete ordered move words from \(N\) chips at
zero. Then
\[
\frac{N^2}{18}\log N-O(N^2)\le\log H_N\le N^2\log N+O(N^2).
\]
For fixed \(0<\alpha<1/18\), both complete histories of length
at most \(\alpha N^2\) and histories with a forward normal form
of at most that length have uniform probability at most
\(\exp(-(1/18-\alpha)N^2\log N+O(N^2))\).

Overlay four translated split-stable alternating boards to obtain
an interval of width \(N/2-O(\log N)\) with at least two chips at
each site. Firing every site once in any order gives factorially
many move words and leaves a shorter double-stock interval. The
abelian split stabilization allows the four smaller histories to
vary independently, giving the coefficient \(1/18\) after
recursion. The upper bound uses the linear move alphabet and
quadratic maximum length. The normal-form fibre weights are at
most \(\exp(O(N\log N))\). The signed contribution of the long
all-even normal forms remains open.
[Proof and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1294#issuecomment-7362187158)
