# Benfield and Lippard's Question 4.32

## Abstract

A two-adic inequality on the two ranks determines when their least common multiple modulus has one zero per Pisano period.

**Definition 1.1 (The integer K-Fibonacci recurrence).**

Lean statement: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kFib`

*Formalization.* `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kFib` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The initial terms are F₀ = 0 and F₁ = 1. The recurrence is Fⱼ₊₂ = K Fⱼ₊₁ + Fⱼ. In the repository's Lucas convention the coefficients are p = K and q = −1.

**Definition 1.2 (Rank of apparition).**

Lean statement: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.rank`

*Formalization.* `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.rank` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

For a positive modulus d, the Lucas entry point is the first positive index at which Fⱼ vanishes modulo d. The zero indices are its multiples.

**Definition 1.3 (The recurrence state modulo d).**

Lean statement: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kStep`

*Formalization.* `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kStep` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The state (x, y) maps to (y, Ky + x) modulo d. Iterating from (0, 1) gives the reductions of consecutive terms of the integer recurrence.

**Definition 1.4 (Least positive Pisano period).**

Lean statement: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kPeriod`

*Formalization.* `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kPeriod` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

For d > 0 this is the first positive return of (0, 1) and equals the order of the companion matrix with rows (K, 1) and (1, 0).

**Definition 1.5 (Zero count in one period).**

Lean statement: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.order`

*Formalization.* `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.order` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

Count every zero residue at indices from zero through period minus one. The multiples of the rank in this interval give the quotient of period by rank.

**Theorem 1.6 (When the combined order is one).**

Lean statement: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.question432_exact`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.question432_exact` (`✓ std3`). ∎

*Resolves.* `Problems/benfield-lippard-2025-pisano-question-4-32` (proved) by `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.question432_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"benfield-lippard-2025-pisano-question-4-32","declaration_gid":"D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.question432_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

For every even integer K and positive natural moduli m and n, with at least one of m and n even, suppose the zero count at m is one and the zero count w at n is two or four. The zero count at lcm(m,n) is one exactly when v₂(rank at n) + v₂(w) ≤ v₂(rank at m). This gives both directions of the criterion asked for on printed page 14 of arXiv:2407.20048v2.

The rank and period lcm identities hold even when the moduli share factors. The two reductions detect zero terms and detect identity of companion powers. These laws are stated in Theorems 4.3 and 4.19 of the source. The period, rank and zero-count factorization is Theorem 4.2. The underlying laws are due to Renault. `D5/L/renault2013periodrankorder`

Writing a and b for the positive ranks at m and n, the combined count is lcm(a, wb) / lcm(a, b). The denominator divides the numerator, so the quotient equals one exactly when wb divides lcm(a, b). Because w is two or four, only the exponent of two can obstruct that divisibility. The parity premises on K and on the moduli preserve the printed scope. The derivation uses positivity and the given local zero counts.

## References

- Truth anchor: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kFib`
- Truth anchor: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kPeriod`
- Truth anchor: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.kStep`
- Truth anchor: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.order`
- Truth anchor: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.question432_exact`
- Truth anchor: `D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.rank`
- Dependency: [D5/S1/Recurrence/LucasCompanion](../LucasCompanion.md)
