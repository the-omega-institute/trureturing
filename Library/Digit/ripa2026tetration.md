---
bibkey: ripa2026tetration
authors: Marco Ripà; Gabriele Di Pietro
year: 2026
title: A compact notation for peculiar properties characterizing integer tetration
doi: 10.7546/nntdm.2026.32.3.477-496
url: https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf
claim: "Appendix B, Conjecture 3.1, equation (3.4), final branch. In every composite squarefree radix r > 1, the eventual congruence speed of an integer base a > 1 with r ∤ a is at least the minimum of the eventual speeds of its distinct prime divisors."
strata_touched:
  - D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality
license: citation-only
triage: anchor
---

# Constant congruence speed in composite squarefree radices

Marco Ripà and Gabriele Di Pietro, *Notes on Number Theory and Discrete Mathematics* 32(3), 477–496 (2026). Appendix B, Conjecture 3.1, equation (3.4), p. 493 gives the composite squarefree branch. Page 494 identifies its inequality as genuinely conjectural.

## Verified locator

DOI `10.7546/nntdm.2026.32.3.477-496`. Appendix B, Conjecture 3.1, (3.4), pp. 493–494. [Journal PDF](https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf) · [DOI](https://doi.org/10.7546/nntdm.2026.32.3.477-496)

## Statement and scope

With the left side $v_{\bar b}^{[r]}(a)$, the final branch reads “$\ge \min\{v_{\bar b}^{[r]}(p_i):i=1,2,\ldots,\omega(a)\}$ if $r\in(S\setminus P)$.” Here $S$ is the class of squarefree radices, $P$ the primes and $p_i$ the distinct prime divisors of $a$. The standing hypotheses are integer radix $r>1$, integer base $a>1$ and $\operatorname{rad}(r)\nmid a$. Squarefreeness identifies $\operatorname{rad}(r)$ with $r$. The issue’s Lean bindings require existence of the base and prime-factor speeds and the inequality for every compatible assignment. [Issue #24512](https://github.com/the-omega-institute/trureturing/issues/24512)

At height $b\ge1$, the source compares the largest radix exponents for the consecutive pairs at $(b-1,b)$ and $(b,b+1)$. Its constant value is the speed that holds throughout a positive-height tail. The journal separately gives prime-radix formulas and discusses the nonsquarefree case.

## Related literature

Ripà’s follow-up gives modular stabilization in Lemma 3.1, local valuation increments in Lemma 3.2 and the reduction to unit radix primes in §7. The sentence after Theorem 4.1 expressly leaves the composite squarefree multiplicative inequality outside its scope. Shapiro and Shapiro give an earlier modular stabilization argument. The journal’s Remark 5 points to explicit formulas for radices 6 and 10. The supplied source check found no prior proof of the full factor inequality in these references. Publication priority remains unverified. [Follow-up v1](https://arxiv.org/pdf/2611.10018v1) · [Shapiro–Shapiro](https://math.colgate.edu/~integers/h23/h23.pdf) · [Ripà–Onnis](https://doi.org/10.7546/nntdm.2022.28.3.441-457)
