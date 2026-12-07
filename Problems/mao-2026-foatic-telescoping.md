---
slug: mao-2026-foatic-telescoping
bibkey: mao2026foatic
doi: null
url: https://arxiv.org/abs/2610.40882v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ArrowThirtyTwoOneThreeDecomp.hat_last_entry_eq_max
---

# Mao's first two Foatic telescoping conjectures

## Problem

For every positive size \(N\) and every permutation \(\pi\in S_N\), write
\(\mathrm{fix}_i(\pi)=[\pi(i)=i]\). Let \(F\) be the canonical Foata
bijection, \(C\) the one-line value complement, and \(R\) the one-line
position reversal. With \(\tau_C=C\circ F^{-1}\circ C\circ F\) and
\(\tau_R=R\circ F^{-1}\circ R\circ F\), the first two rows assert

$$
\begin{aligned}
\mathrm{fix}_1(\pi)-\mathrm{fix}_N(\pi)
  &=\mathrm{fix}_1(\pi)-\mathrm{fix}_1(\tau_C(\pi)),\\
\mathrm{fix}_1(\pi)-\mathrm{fix}_N(\pi)
  &=-\mathrm{fix}_N(\pi)-(-\mathrm{fix}_N(\tau_R(\pi))).
\end{aligned}
$$

[Versioned Table 4](https://arxiv.org/html/2610.40882v1#S7.T4)

## Motivation

A pointwise difference identifies a concrete telescoping function for each
action. Summing around any orbit gives zero.
[Preregistration #38289](https://github.com/the-omega-institute/trureturing/issues/38289)

## Gap

Section 7 distinguishes the two conjectured functions from the earlier
orbit-average results. Its finite verification leaves arbitrary size open
in the cited version.
[Versioned Section 7](https://arxiv.org/html/2610.40882v1#S7)

## Route

The final letter of a word maps to its maximum under the record-cut
inverse. The canonical word ends in \(N\) exactly when the input fixes
\(N\), and starts in 1 exactly when it fixes 1. Substituting the respective
complement and reversal laws gives
\(\mathrm{fix}_1(\tau_C(\pi))=\mathrm{fix}_N(\pi)\) and
\(\mathrm{fix}_N(\tau_R(\pi))=\mathrm{fix}_1(\pi)\).

## Falsifier

One positive size and one permutation violating either displayed signed
identity, with the specified canonical cycle and one-line conventions,
would falsify that row.

## Evidence

The Lean model uses permutations of `Fin (n + 1)` and labels the entries
and positions by their value plus one. It verifies the forward canonical
cycle word, both inverse laws, and the one-line effect of each operation.
The two conclusions are `table4_row1` and `table4_row2`.

## Triage

Both pointwise identities hold at every positive size. At size one their
two endpoint indicators coincide and both differences are zero.

## ASSUMED-UNVERIFIED

Global literature completeness and priority remain unverified.
