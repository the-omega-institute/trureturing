---
slug: lee-vindas-melendez-wang-2026-ehrhart-suffix-swap
bibkey: lee2026snakeehrhart
doi: 10.1016/j.disc.2026.115072
url: https://arxiv.org/abs/2411.18695v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.result
---

# The unrestricted Ehrhart suffix-swap conjecture

## Problem

Eon Lee, Andrés R. Vindas-Meléndez, and Zhi Wang ask whether `[t^k] L(φᵢ(w); t) ≤ [t^k] L(w; t)` for positive degrees in Conjecture 5.3, p. 29. The unrestricted reading ranges over finite generalized snake words and every index of the word, including the leading epsilon at index 1 as specified in Definition 4.17. The polynomial counts lattice points in dilates of the order polytope (§2.2, p. 5) of the generalized snake poset (Definition 2.2, p. 3). [arXiv v2](https://arxiv.org/pdf/2411.18695v2) · [Preregistration #40650](https://github.com/the-omega-institute/trureturing/issues/40650)

## Motivation

The paper proves a coefficient inequality for the h-star polynomial in Theorem 4.19 when the adjacent letters at the cut agree or the swap is global. Conjecture 5.3 asks about Ehrhart coefficients and gives no adjacent-letter condition in its displayed assertion.

## Gap

The authors' Example 2.10 already computes the two volumes used by the counterexample. The literature check in the preregistration found no separate refutation in the searched scope. Lemma 3.9 of von Bell, Braun, Hanely, Serhiyenko, Vega, Vindas-Meléndez, and Yip gives volume nonincrease at equal-adjacent-letter cuts and volume equality for the global swap. Their Theorem 3.10 gives the extremal normalized volumes. [arXiv:2102.11306v2, §3.1, p. 8](https://arxiv.org/pdf/2102.11306v2#page=8)

## Route

Take `w = εRL`, `i = 3`, and `k = 8`. Definition 4.17 flips the last letter and gives `φ₃(w) = εRR`. Definition 2.2 gives both posets the covers `1≺0, 2≺0, 3≺1, 3≺2, 5≺3, 5≺4, 4≺2, 7≺5, 7≺6`. The remaining cover is `6≺3` for εRL and `6≺4` for εRR.

The counting bijection sends a lattice point at dilation `t` to an order-preserving assignment to `0,…,t`. Group the assignments by their image, so each surjection onto `k` ranks contributes the binomial polynomial `binom(t+1,k)`. Its degree is `k` and its leading coefficient is `1/k!`. In degree eight the contributing surjections are the linear extensions. The regular snake has 12 and the ladder has 14, giving the strict increase `12/8! = 1/3360 < 14/8! = 1/2880`. Exchanging labels 1 and 2 identifies εRL with the εLR used in Example 2.10.

## Falsifier

The witness requires the paper's epsilon indexing, precisely the covers of Definition 2.2, and the polynomial agreeing with every nonnegative integral dilate count. An equal-adjacent-letter restriction excludes this witness because the cut is between R and L.

## Evidence

The Lean declaration `D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.result` proves `¬ claim`. Its axiom closure comprises `Classical.choice`, `Quot.sound`, and `propext`. The result is the selected `refutes` theorem and qualifies for the §3.9 four-slot registration exception. The claim and the refutation have matching Scribe descriptions. [Lean source](../D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.md) · [Literature note](../Library/Convexity/lee2026snakeehrhart.md)

## Triage

Tier 1 external named conjecture. The admission basis is `open-problem-resolution` under #40650. Lean refutes the unrestricted arXiv v2 assertion. A cut with unequal letters can increase the leading coefficient by mapping a regular snake to the ladder. The witness falls outside Theorem 4.19 and the earlier volume swap lemma. The Ehrhart coefficient inequality with the equal-adjacent-letter or global-swap restriction remains undecided here.

## ASSUMED-UNVERIFIED

The journal record is identified by DOI. Its publisher returned HTTP 403 for the full text, and its wording has not been compared with arXiv v2. The literature check is bounded to the sources searched. [Journal record](https://doi.org/10.1016/j.disc.2026.115072)
