# Return intervals and rotation counts

## Abstract

Ceiling-step bounds and an upper convergent give return intervals and finite rotation counts.

**Theorem 1.1 (Return after the two runs).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.candidate_returns`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.candidate_returns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

Put λ = 3/2 and δ = 1 − λʳ/2ˢ. If r is at least four and 0 < δ ≤ 10⁻⁶, each positive integer in the closed interval [(27/25)/δ, (109/100)/δ] that is indivisible by 16 returns after r up steps followed by s down steps.

An even up input loses one factor of two. Among the first four inputs there is therefore an odd one, giving a normalized rounding contribution of at least 8/81. The upper rounding bound and the exact down-iterate interval then give the return.

**Theorem 1.2 (Large upper convergents).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.exists_upperConvergent`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.exists_upperConvergent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

For every natural threshold N there are positive lengths r ≥ N and s, and integers u and v with ur + vs = 1. With α = log(3/2)/log 2, the signed error satisfies 0 < s − rα ≤ 1/r. The ratio α is irrational by the incompatibility of positive powers of 3 with powers of 2.

Use odd-indexed convergents, for which the continued-fraction error has the required sign. The denominator bound supplies arbitrarily large r, and the continuant determinant supplies the Bézout identity.

**Theorem 1.3 (Counting hits in a translated interval).**

Lean statement: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.card_translated_rotation_window`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.card_translated_rotation_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Oleg Vasilyev (2026). *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. URL: <https://arxiv.org/html/2611.20344v2#S7.Thmtheorem7>.

*Commentary.*

For integers r and s with s > 0 and a Bézout identity, put E = sθ − r ≥ 0. Count integers 0 ≤ k < s for which some integer m has m − kθ in the closed real interval [l,h], where l ≤ h.

Choose one such m at each hit. The integer sm − rk lies in [sl, sh + sE]. Equality of two codes forces s to divide the difference of the indices by the Bézout identity. Since both indices lie in [0,s), the code is injective, so the number of hits is at most s(h − l) + sE + 1.

## References

- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.candidate_returns`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.card_translated_rotation_window`
- Truth anchor: `D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic.exists_upperConvergent`
- Dependency: [D5/S1/Dynamics/Recurrence/VasilyevForceDivergenceRefutation](../VasilyevForceDivergenceRefutation.md)
- Dependency: [D5/S1/Phase/CharacteristicPalindromeContinuants](../../../Phase/CharacteristicPalindromeContinuants.md)
