---
bibkey: pudelko2025modular
authors: Marc T. Pudelko
year: 2025
title: Modular Periodicity of Random Initialized Recurrences
doi: null
url: https://arxiv.org/abs/2510.24882v5
claim: Conjecture 2 asks for the period count of the alternating prime cyclotomic recurrence, while Conjecture 8 and equation (14) predict that the bounded-initialization probability of a Fibonacci absolute minimum at position zero converges to one quarter.
strata_touched:
  - D5/S1/Recurrence/Periodic/PudelkoPhiTwoP
  - D5/S1/Recurrence/PudelkoFibonacciMinimumLimitRefutation
license: citation-only
triage: anchor
---

# Modular periodicity of random initialized recurrences

Pudelko studies the Fibonacci recurrence and its parity analogue under random
integer initialization. Conjecture 8 states a proposed distribution for the
position of the absolute minimum, with value `P(0)=1/4` for position zero.
The following remark makes the probability operational for bounded integer
initializations in `[-N,N]^2`: equation (14) expects
`P_N(n)=P(n)+epsilon(N)` with `epsilon(N)` tending to zero as `N` tends to
infinity. The present formal statement uses this bounded-square reading for
the Fibonacci recurrence and position zero. A global minimum is allowed to be
tied, which gives position zero the largest count among the usual tie rules.

The repository refutes that clause by an unbounded family. For every natural
`t`, the number of initial pairs in the square of radius `6t` for which zero is
a global absolute-value minimizer is at most `30t^2+10t+1`. For `t>=3`, the
corresponding probability is at most `2/9`, so it cannot converge to `1/4`.
The bounded literature audit through 17 September 2026 found no later
independent proof or refutation of this clause. Exhaustive publication
priority remains unverified.

## Alternating prime cyclotomic period count

Section 2, Conjecture 2 and equation (5) count the distinct periods
of the recurrence with characteristic polynomial `Phi_(2p)(x) =
sum_{i=0}^{p-1} (-x)^i` over all initial vectors modulo positive `m`,
for odd prime `p`. The worked example at `p=5,m=10` selects the
joint-divisibility row of the printed formula. The first two rows must
therefore be read with the other divisibility excluded. The fourth
case, when neither prime divides the modulus, is implicit in the
problem's quantifiers.

The count is
`(m^(p-1) + (p-1)*(1+gcd(p,m)) + gcd(2,m)^(p-1))/(2*p)`.
The exact recurrence-to-word conjugacy and cyclic least-block
criterion prove this count for every allowed modulus, including one.
The four rational cases agree with the three printed expressions on
their disjoint domains and complete the missing case.

## Verified locator

- URL: https://arxiv.org/abs/2510.24882v5
- arXiv: 2510.24882v5, section 3, Conjecture 8, equation (13), and the
  bounded-initialization remark containing equation (14).

- arXiv: 2510.24882v5, section 2, printed pp. 3–4, Conjecture 2, equation (5),
  and the example at p=5, m=10.
