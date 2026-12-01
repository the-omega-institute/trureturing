---
slug: talmage-2026-list-reversal-maximum-monotonicity
bibkey: talmage2026listreversal
doi: 10.48550/arXiv.2611.25115
url: https://arxiv.org/abs/2611.25115v1
triage: theorem
motivation_gids:
  - D5/S0/Rewriting/TalmageListReversalRefutation.result
---

# Maximum-entry monotonicity in Muñiz’s list reversal

## Problem

In *A Density Bound for Muñiz’s List Reversal*, arXiv:2611.25115v1, §4,
third discussion bullet, printed and PDF p. 11, Alan Talmage writes:

> The irreversible lists found by computer search in A suggest a conjecture
> that reversibility is monotonic in n, in the sense that replacing the maximum
> value n in an irreversible list with n + 1 (leaving the rest of the list
> unchanged) must yield an irreversible list. No counterexamples to the
> conjecture are presently known, but it is not clear if that is an artifact of
> only having data on short lists.

The puzzle on pp. 1–2 uses finite ordered lists of distinct positive integers.
A split replaces an entry by two ordered positive summands at the same
position. A combine replaces an adjacent pair by its sum at those positions.
All other entries retain their order. Both endpoints of a move must be
valid under the same cap. For reversal, the cap is fixed at the maximum
of the starting list. [Versioned PDF](https://arxiv.org/pdf/2611.25115v1#page=11)

For any positive natural number `n` and arbitrary lists `P, S : List Nat`,
the conjecture asserts that if `P ++ [n] ++ S` is valid at cap `n` and
cannot reach its reverse, then `P ++ [n+1] ++ S` cannot reach its reverse
at cap `n+1`. The displayed maximum occurs in each list, and the respective
bounds make those maxima exact. Distinctness makes the occurrence unique.

## Motivation

Appendix A, printed and PDF p. 12, lists `[1, 2, 8, 3]` among the known
irreversible inputs. Raising its maximum to 9 allows the split `9 = 4 + 5`
and yields a reversal.

## Gap

The separately parameterized fixed-cap variant in the fourth discussion
bullet has its own example. The result here addresses the third bullet,
where each cap equals its own input maximum. The bounded literature and
repository searches attached to #37366 found no prior resolution of that
claim. Comprehensive publication priority remains unverified.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/37366)

## Route

At cap 8 all possible first moves from `[1, 2, 8, 3]` are excluded:

| Operation | Candidates | Obstruction |
| --- | --- | --- |
| Split 1 | None | Both summands must be positive |
| Split 2 | `1 + 1` | Repeated 1 |
| Split 8 | `1 + 7`, `2 + 6`, `3 + 5` in both orders | An unchanged entry repeats |
| Split 8 | `4 + 4` | Repeated 4 |
| Split 3 | `1 + 2`, `2 + 1` | Unchanged entries repeat |
| Combine 1 and 2 | `3` | Repeats the last entry |
| Combine 2 and 8 | `10` | Exceeds 8 |
| Combine 8 and 3 | `11` | Exceeds 8 |

Every nonempty path would have a first move. The empty path ends at the
starting list, which differs from its reverse.

At fixed cap 9, the six moves are:

| Step | Operation | Result |
| --- | --- | --- |
| 1 | Split 9 into 4, 5 | `[1, 2, 4, 5, 3]` |
| 2 | Combine 2, 4 into 6 | `[1, 6, 5, 3]` |
| 3 | Combine 1, 6 into 7 | `[7, 5, 3]` |
| 4 | Split 3 into 2, 1 | `[7, 5, 2, 1]` |
| 5 | Split 7 into 3, 4 | `[3, 4, 5, 2, 1]` |
| 6 | Combine 4, 5 into 9 | `[3, 9, 2, 1]` |

The final list is the reverse of `[1, 2, 9, 3]`.

## Falsifier

A legal first move at cap 8, an illegal edge in the displayed cap-9 path,
or a mismatch between an input maximum and its cap would invalidate this
certificate. The arguments above exclude all three.

## Evidence

`D5/S0/Rewriting/TalmageListReversalRefutation.result` proves the literal
negation of the universal claim. The proof uses pinned Mathlib list and
reachability lemmas with no direct frozen dependencies.

## Triage

The first-tier problem has a refutation by a certified instance under
`open-problem-resolution`. The proof constructs the six-step path and
excludes every first move for the original list.

## ASSUMED-UNVERIFIED

Comprehensive priority remains unverified. General web indexing and
unexamined solver outputs may contain earlier computations. The source
and repository searches linked above establish the stated bounded result.
