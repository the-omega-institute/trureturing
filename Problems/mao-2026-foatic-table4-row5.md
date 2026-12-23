---
slug: mao-2026-foatic-table4-row5
bibkey: mao2026foatic
doi: null
url: https://arxiv.org/abs/2610.40882v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FundamentalBijection/MaoFoatic.canonical_ends_max_iff_fixes_max
---

# Mao's Foatic telescoping conjecture for inversion–rotation

## Problem

For every positive integer \(N\) and \(\pi\in S_N\), write
\(\mathrm{fix}_i(\pi)=[\pi(i)=i]\). Let \(F\) erase the parentheses from
the canonical cycles, ordered by increasing maxima, each written starting
at its maximum. Let \(I\) invert a permutation and let \(Q^2\) denote
one-line reverse complementation. Row 5 of Table 4 asserts that
for \(\tau=Q^2\circ F^{-1}\circ I\circ F\),
$$
\mathrm{fix}_1(\pi)-\mathrm{fix}_N(\pi)
=\mathrm{fix}_1(\pi)-\mathrm{fix}_1(\tau(\pi)).
$$
[Versioned Table 4](https://arxiv.org/html/2610.40882v1#S7.T4)

The caption of Table 4 also conjectures the potential
\(-\mathrm{fix}_N\) for rows 5–7. For the same row 5 action,
every positive size and every permutation, this gives
$$
\mathrm{fix}_1(\pi)-\mathrm{fix}_N(\pi)
=-\mathrm{fix}_N(\pi)-(-\mathrm{fix}_N(\tau(\pi))).
$$

## Motivation

The pointwise identity identifies the proposed telescoping function.
Its differences sum to zero around every orbit of the Foatic map.
[Preregistration #39124](https://github.com/the-omega-institute/trureturing/issues/39124)
[Caption potential preregistration #41837](https://github.com/the-omega-institute/trureturing/issues/41837)

## Gap

The caption records exact verification at sizes 4 through 7.
Section 7 conjectures the proposed function at arbitrary size.
The older Foatic literature reports orbit averages for the endpoint
difference. [Older results](https://arxiv.org/abs/2008.03292v1)

## Route

Set \(w=F(\pi)\) and \(u=F^{-1}(w^{-1})\). Rotation is conjugation
by label reversal, so \(Q^2(u)\) fixes 1 exactly when \(u\) fixes \(N\).
A canonical Foata word ends in \(N\) exactly when its underlying
permutation fixes \(N\), because the final cycle starts with \(N\).
Apply this fact to \(u\) and \(\pi\), and use that \(w^{-1}\) fixes \(N\)
exactly when \(w\) does.
For the caption potential, the canonical Foata word begins with 1
exactly when its underlying permutation fixes 1. Word inversion
preserves this condition, and rotation transports it to label \(N\),
so \(\mathrm{fix}_N(\tau(\pi))=\mathrm{fix}_1(\pi)\).

## Falsifier

Any permutation at a positive size violating either displayed signed
identity under the specified composition would falsify the corresponding
potential conjecture.

## Evidence

Lean represents paper size \(N\) by \(n+1\) and paper labels by
their zero-based indices plus one. The theorem `table4_row5` in
`MaoFoaticRowFive` proves the identity on all permutations of
`Fin (n + 1)` using the frozen Foata endpoint and inverse laws.
The declaration
`D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining.table4_row5_caption`
proves the caption potential for the same action and permutation type.

## Triage

The pointwise identity holds for every positive size. At size one both
endpoint indicators are one and both differences are zero. The invariant
used in the proof is preservation of the last fixed-point condition by
inverting the Foata word. Rotation transports that condition to the
first label. The orbit average follows by summation.

## ASSUMED-UNVERIFIED

The full dissertation of Sheridan-Rossi and literature priority beyond
the consulted sources remain unverified.
