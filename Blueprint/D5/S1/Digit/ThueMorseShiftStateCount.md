# Minimum state counts of binary Thue–Morse shifts

## Abstract

The exact minimum state count for every binary Thue–Morse shift.

**Definition 1.1 (Finite carry-parity formula).**

Lean statement: `D5/S1/Digit/ThueMorseShiftStateCount.stateCount`

*Formalization.* `D5/S1/Digit/ThueMorseShiftStateCount.stateCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let L be the binary bit length of c, with L = 0 at c = 0. Set M = 2^L. The offsets are the floors and ceilings of c / 2^k for 0 ≤ k ≤ L.

For each 0 ≤ r < M take the Boolean carry flag e = false, and also take e = true when r + c ≥ M. At offset s the row is t((r + s) mod M) xor t(r) xor (e if r + s ≥ M, otherwise false). The formula is twice the number of distinct rows. At c = 0 there is one row and the count is two.

**Theorem 1.2 (All-word residual equivalence).**

Lean statement: `D5/S1/Digit/ThueMorseShiftStateCount.residual_eq_iff_profile_eq`

*Proof.* Machine-checked in Lean as `D5/S1/Digit/ThueMorseShiftStateCount.residual_eq_iff_profile_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every c, n and m, appending any finite binary suffix to a prefix of value n gives the same shifted parity as appending it to a prefix of value m exactly when t(n + s) = t(m + s) for every offset s.

For a suffix of length k and value v, its offset is floor((c + v) / 2^k). Dyadic splitting adds the same low-bit parity on either side. Every offset has a fixed-width witness with v = 0 or v = 2^k − 1, and suffixes longer than L introduce no extra offsets.

**Theorem 1.3 (Attainment and universal lower bound).**

Lean statement: `D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count`

*Proof.* Machine-checked in Lean as `D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count` (`✓ std3`). ∎

*Resolves.* `Problems/moradi-rampersad-shallit-2026-binary-thue-morse-shift` (proved) by `D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"moradi-rampersad-shallit-2026-binary-thue-morse-shift","declaration_gid":"D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

For each c, the constructed Boolean-output automaton has exactly stateCount c states, all reachable. Its output on each finite most-significant-digit-first word w is t([w]₂ + c), including the empty word and every leading-zero padding. Every deterministic binary-input Boolean-output automaton correct on that domain has at least stateCount c states.

The automaton stores the parity at offset zero and the normalized row. The four adjacent parity pairs at high prefixes 0, 1, 2 and 5 realize both colors independently of each allowed row. On a bit b the full row at s is read at floor((s + b) / 2) and combined by xor with the parity of (s + b) mod 2. The output reads offset c. A suffix witnessing a differing offset distinguishes the corresponding prefixes in every correct machine.

## References

- Truth anchor: `D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count`
- Truth anchor: `D5/S1/Digit/ThueMorseShiftStateCount.residual_eq_iff_profile_eq`
- Truth anchor: `D5/S1/Digit/ThueMorseShiftStateCount.stateCount`
- Dependency: [D5/S0/Automata/DFAOStateLowerBound](../../S0/Automata/DFAOStateLowerBound.md)
- Dependency: [D5/S1/Words/ThueMorseDyadic](../Words/ThueMorseDyadic.md)
