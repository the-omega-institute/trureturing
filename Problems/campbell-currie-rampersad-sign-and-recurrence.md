---
slug: campbell-currie-rampersad-sign-and-recurrence
bibkey: campbell2025reduced
doi: 10.48550/arXiv.2509.16034
triage: theorem
motivation_gids:
  - D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd
  - D5/S1/Words/Complexity/ThueMorseReducedAbelianEven
---

# The signed gap and recurrence for reduced abelian Thue–Morse complexity

## Problem

Campbell, Currie and Rampersad ask how to determine the sign of
`rho(4n+2) - rho(4n)` when it is nonzero, and for a recursion for `rho(4n)`.
Both questions appear in Section 3 (Conclusion), page 15 of arXiv:2509.16034v1
and printed page 14 of the verified *INTEGERS* **26** (2026), A34 version.
[arXiv v1](https://arxiv.org/pdf/2509.16034v1) · [Journal PDF](https://math.colgate.edu/~integers/aa34/aa34.pdf)

Here `rho` is the reduced abelian complexity of the Thue–Morse word. It counts
classes of length-`n` factors over all starting positions. Two factors are
equivalent if collapsing every maximal constant run to one letter gives
words with the same letter multiplicities. Lean's `R n` uses those exact factor
lengths. Its Thue–Morse letters are indexed from zero, so the paper's `t(n+1)`
and `t(3n+1)` are `thueMorse n` and `thueMorse (3*n)`.
[Library note](../Library/Words/campbell2025reduced.md)

## Motivation

The existing `reducedAbelianComplexity_odd` gives `R(2n+1) = R(n+1)` for every
natural `n`. Equation (11), proved by `reducedAbelianComplexity_even_difference`
for `n > 0`, gives the absolute gap as zero when `thueMorse n = thueMorse (3*n)`
and one otherwise. [Odd recurrence dossier](thue-morse-reduced-abelian-odd.md) ·
[Equation (11) dossier](campbell-currie-rampersad-eq-11.md)

## Gap

The absolute gap gives no direction in the nonzero case. A relation between
`R(4n)` and `R(4n+2)` alone also gives no way to evaluate either count from a
smaller argument. The signed gap and both even branches follow by identifying
the common contribution and computing the two endpoint weights separately.

## Route

Let `A(n) = (a,b,c,d)` give the minimum and maximum alternation counts modulo
two at `n` edges, then at `n+1` edges. These are extrema over factors of lengths
`n+1` and `n+2`. Starting at `A(0) = (0,0,0,1)`, read the binary digits of `n`
from most to least significant. The digit transitions are

```text
A(2n)   = (b, a, 1-d, 1-a)
A(2n+1) = (1-d, 1-a, d, c)
```

The parity invariant follows from the extrema recurrences in Lemma 2.
Lemma 3 gives the run interval endpoints. For `n > 0`, the two run intervals
share the interval for `R(n+1)` shifted up by `2n`, which preserves the weight
`1 + (r mod 2)`.
The extra lower endpoint for `4n` has weight `1+a`, and the extra upper endpoint
for `4n+2` has weight `1+b`. Writing `a(n)` and `b(n)` for the first two
coordinates yields

```text
R(4n)   = R(n+1) + 1 + a(n)           (n > 0)
R(4n+2) = R(n+1) + 1 + b(n)           (n > 0)
R(4n+2) - R(4n) = b(n) - a(n) in Z    (n > 0)
R(0) = 1, R(2) = 3, R(2) - R(0) = 2 in Z
```

For positive `n`, the signed gap is `+1` for `(a(n),b(n)) = (0,1)`, `-1` for
`(1,0)`, and zero for equal bits. The recursive argument `n+1` is strictly
smaller than `4n`, `4n+2` and `2n+1` whenever `n > 0`. The odd recurrence and
the single-letter base `R(1)=2` complete the recursion.

## Falsifier

A positive `n` for which either even equality or the signed difference fails
for the exact all-start counts would falsify the corresponding formula.
At zero, the three base equalities provide the separate comparison.

## Evidence

- `D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.reducedAbelianComplexity_even_recurrence_and_signed_difference`
  states the two even equalities and the integer difference for every natural
  `n`, with the zero branches included.
- `D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd.reducedAbelianComplexity_odd`
  supplies the odd branch and `reducedAbelianComplexity_two` supplies `R(2)=3`.
- `D5/S1/Words/Complexity/ThueMorseReducedAbelianEven.reducedAbelianComplexity_even_difference`
  supplies the absolute-value comparison with the two Thue–Morse letters.
- The source correspondence and verified journal locator are recorded in the
  [Library note](../Library/Words/campbell2025reduced.md). The two questions are
  tracked together in [trureturing #43097](https://github.com/the-omega-institute/trureturing/issues/43097).

## Triage

### What the settlement shows

Even translation of the shared run interval leaves one endpoint weight on
each side. The binary parity state computes those two weights for every
positive `n`. This supplies the sign missing from equation (11) and makes
`R(4n)` and `R(4n+2)` computable from `R(n+1)`. The odd branch and the three
initial values then determine every factor length. The positive-index
restriction for equation (11) is necessary because the empty-factor gap is two.

## ASSUMED-UNVERIFIED

The correspondence between the published definition and the Lean class count
is a reading of the two definitions. First-publication priority for the signed
formula and recurrence is unverified.
