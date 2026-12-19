# Bosma–Dekking–Steiner Conjecture 20

## Abstract

The unique positive metallic-mean tail is the limit of ordinary truncations and has the Beatty floor predicted by Bosma, Dekking, and Steiner.

**Definition 1.1 (Partial denominators).**

Lean statement: `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.base`

*Formalization.* `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.base` (`✓ std3`).

*Citation.* Robbert Fokkink, Gandhar Joshi (2025). *On Cloitre's hiccup sequences*. DOI: [10.1007/s11139-025-01305-1](https://doi.org/10.1007/s11139-025-01305-1). URL: <https://arxiv.org/abs/2507.16956v4>.

*Commentary.*

The parameter u is a positive integer. The partial denominator at index n is un − 1 in Equation (11) of Fokkink and Joshi, arXiv:2507.16956v4, Section 4.

**Definition 1.2 (The metallic-mean Beatty line).**

Lean statement: `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.beattyLine`

*Formalization.* `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.beattyLine` (`✓ std3`).

*Citation.* Robbert Fokkink, Gandhar Joshi (2025). *On Cloitre's hiccup sequences*. DOI: [10.1007/s11139-025-01305-1](https://doi.org/10.1007/s11139-025-01305-1). URL: <https://arxiv.org/abs/2507.16956v4>.

*Commentary.*

For a = (u + √(u² + 4))/2 and D = 2a − u, the line is xₙ = an − (1 + a)/D. The slope is the existing metallicValue u and floors take values in the integers.

**Definition 1.3 (Finite continued-fraction tails).**

Lean statement: `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.ordinaryTruncation`

*Formalization.* `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.ordinaryTruncation` (`✓ std3`).

*Citation.* Robbert Fokkink, Gandhar Joshi (2025). *On Cloitre's hiccup sequences*. DOI: [10.1007/s11139-025-01305-1](https://doi.org/10.1007/s11139-025-01305-1). URL: <https://arxiv.org/abs/2507.16956v4>.

*Commentary.*

At depth k from index n, start at index n+k with its partial denominator u(n+k) − 1 and step backward by y ↦ uj − 1 + j²/y for j from n+k−1 down to n. Depth zero returns the partial denominator at n. At u = n = 1 this is zero, and every denominator used in a backward division at positive indices is positive.

**Theorem 1.4 (The unique positive initial value and its Beatty floors).**

Lean statement: `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.conjecture20`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.conjecture20` (`✓ std3`). ∎

*Resolves.* `Problems/bosma-dekking-steiner-conjecture-20` (proved) by `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.conjecture20`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bosma-dekking-steiner-conjecture-20","declaration_gid":"D5/S1/Recurrence/Asymptotic/BosmaConjecture20.conjecture20","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Robbert Fokkink, Gandhar Joshi (2025). *On Cloitre's hiccup sequences*. DOI: [10.1007/s11139-025-01305-1](https://doi.org/10.1007/s11139-025-01305-1). URL: <https://arxiv.org/abs/2507.16956v4>.

*Commentary.*

For each natural u ≥ 1 there is exactly one real initial value s₁ whose forward orbit sₙ₊₁ = n²/(sₙ − un + 1) is positive at every n ≥ 1. The value at index zero is unrestricted. Positivity makes the forward recurrence equivalent to Equation (13), expressed by IsTail u (−1).

For every such tail t and every fixed n ≥ 1, the ordinary depth-k truncations converge to tₙ as k tends to infinity, and ⌊tₙ⌋ = ⌊xₙ⌋. For all sufficiently large k at that index, the finite truncation itself has floor ⌊xₙ⌋.

Set c = (a − 1)/D and Bₙ = c²/(a(n+c)). One backward step maps the next closed interval [xₙ₊₁, xₙ₊₁+Bₙ₊₁] into (xₙ, xₙ+Bₙ]. The comparison of backward iterates contracts by at most 1/(ua), absorbing ordinary terminal data and any positive recurrence solution. A quadratic norm at m = ⌊xₙ⌋ + 1 gives xₙ + Bₙ < m, so the limit lies strictly inside the floor interval. Convergence then gives the eventual finite-truncation floors.

## References

- Truth anchor: `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.base`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.beattyLine`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.conjecture20`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/BosmaConjecture20.ordinaryTruncation`
- Dependency: [D5/S1/Recurrence/ContinuedFractionTailBeattyRefutation](../ContinuedFractionTailBeattyRefutation.md)
