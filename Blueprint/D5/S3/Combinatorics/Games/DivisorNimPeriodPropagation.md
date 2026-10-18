# Finite-memory mex period propagation

## Abstract

Finite blocks propagate through bounded mex recurrences with periodic forcing, giving a positive eventual period.

**Theorem 1.1 (The actual singleton value).**

Lean statement: `D5/S3/Combinatorics/Games/DivisorNimPeriodPropagation.singleton_grundy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/DivisorNimPeriodPropagation.singleton_grundy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive natural n, the native Divisor Nim Grundy value of the singleton multiset containing n is n. All removals from one through n are legal, and its actual follower values are exactly zero through n minus one. Deletion leaves the empty board of value zero. Both the fixed-board existence argument and the gcd-six recurrence use this value when the sole fixed heap disappears.

**Theorem 1.2 (Positive eventual periods from finite memory).**

Lean statement: `D5/S3/Combinatorics/Games/DivisorNimPeriodPropagation.bounded_mex_recurrence_eventually_periodic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/DivisorNimPeriodPropagation.bounded_mex_recurrence_eventually_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let f be any natural-valued sequence, L a finite set of positive removed amounts at most D, and S a sequence of finite sets of natural numbers. Let N, D and B be arbitrary naturals and T positive. Assume that f is at most B from N onward and that S repeats after T from N onward. At every index at least N plus D, assume that f is the mex of S at that index together with f at every index minus a member of L. Then f has a positive eventual period. Empty L and zero D are included; there is no finite bound on the forcing values.

A state is the complete D-entry block sampled at an index N plus a multiple of T. Its entries lie between zero and B, so two states agree. Strong induction propagates this equality: every lookback is positive and at most D, and both forcing sets have the same phase. The positive difference of the two sampled indices is an eventual period. In native Divisor Nim, induction on the fixed stone sum establishes the forcing period; the uniform bound and literal move recurrence establish the other premises.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/DivisorNimPeriodPropagation.bounded_mex_recurrence_eventually_periodic`
- Truth anchor: `D5/S3/Combinatorics/Games/DivisorNimPeriodPropagation.singleton_grundy`
- Dependency: [D5/S3/Combinatorics/Games/DivisorNimBound](DivisorNimBound.md)
