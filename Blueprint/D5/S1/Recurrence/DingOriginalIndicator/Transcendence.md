# Transcendence of Ding’s original indicator series

## Abstract

Ding’s original indicator series is transcendental over the rational function field for every modulus at least two.

**Definition 1.1 (Original coefficients).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.a`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.a` (`✓ std3`).

*Citation.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For natural m and n, the initial values are aₘ(0) = 0 and aₘ(1) = 1. For positive n, aₘ(2n) = aₘ(n) and aₘ(2n + 1) = aₘ(n) + aₘ(n + e), where e is zero when m divides aₘ(n) and one otherwise. For m ≥ 2 these are the coefficients of Ding’s original indicator sequence. https://arxiv.org/html/2612.17056v2#S10.E1

**Definition 1.2 (Recurrence predicate).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.OriginalRecurrence`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.OriginalRecurrence` (`✓ std3`).

*Citation.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For a natural modulus m and a natural-valued sequence f, the predicate requires the two initial values and both positive-parent equations of (10.1), with f as the sequence. https://arxiv.org/html/2612.17056v2#S10.E1

**Definition 1.3 (Solution of the recurrence).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.sourceSolution`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.sourceSolution` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

At every natural modulus the recursively constructed sequence satisfies the recurrence. Strong induction on the index gives uniqueness, since both possible parent indices in the odd equation are smaller.

**Definition 1.4 (Ordinary generating series).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.indicatorSeries`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.indicatorSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For a sequence f from natural numbers to natural numbers, the coefficient at n is f(n) cast to ℚ.

**Theorem 1.5 (Transcendence in both formal series conventions).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.ding_q5_original_indicator`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.ding_q5_original_indicator` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-original-indicator-transcendence` (proved) by `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.ding_q5_original_indicator`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-original-indicator-transcendence","declaration_gid":"D5/S1/Recurrence/DingOriginalIndicator/Transcendence.ding_q5_original_indicator","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every integer m ≥ 2 and every natural-valued f satisfying (10.1), write A for its ordinary generating series. The image of A in ℚ((x)) is transcendental over the embedded ℚ(x). For every nonzero P in ℚ[x][Y], substituting A for Y gives a nonzero element of ℚ[[x]]. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1

At the index 2^(m−1) + 1 the coefficient is m. In the descendant blocks of this index the first component remains divisible by m. The two child first components are u and 2u, so the descendant mass triples at each step. For the upper bound, use the weight u on a divisible pair (u, v) and u + v otherwise. The total weight of the two children is at most three times the parent weight. Thus the sum of the coefficients over 2^k ≤ n < 2^(k+1) lies between m·3^(k−(m−1)) and 2·3^k for k ≥ m−1. https://arxiv.org/html/2612.17056v2#Thmlemma8

At xₖ = exp(−2/2^k), the real sum A(xₖ) lies between exp(−4)·m·3^(k−(m−1)) and 3·3^k for k ≥ m−1. The coefficients are at most their indices, giving absolute convergence for real x with |x| < 1. The absolute Cauchy product makes real summation at xₖ multiplicative, so a formal polynomial identity gives an identity of these real values.

If pᵢ is a nonzero coefficient of P and has vanishing order rᵢ at 1, the magnitude of pᵢ(xₖ)A(xₖ)^i has upper and lower bounds proportional to (3^i/2^rᵢ)^k. Prime-3 valuations show these bases are distinct. After normalization by the largest base, the leading magnitude stays positive and the other terms tend to zero. Clearing denominators and using the injective Laurent embedding gives the equivalence of the two formal statements.

## References

- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.OriginalRecurrence`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.a`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.ding_q5_original_indicator`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.indicatorSeries`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/Transcendence.sourceSolution`
