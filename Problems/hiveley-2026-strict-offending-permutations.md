---
slug: hiveley-2026-strict-offending-permutations
bibkey: hiveley2026repetition
doi: 10.47443/dml.2026.112
url: https://www.dmlett.com/archive/v17/DML26_v17_pp93-100.pdf#page=8
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.result
---

# A tie refutes Hiveley's strict comparison of offending-permutation counts

## Problem

Aurora Hiveley states the comparison in §4, p. 100 of *Repetition in Permutation Wordle*, Discrete Math. Lett. 17 (2026), 93–100.

> The number of offending permutations for the strategy CSL of length
> \(n \ge 4\) conjecturally exceeds the number of offending permutations
> for any other inductive strategy of the same length, and the number of such
> permutations is counted by the sequence 4, 35, 244, 1813, 14740, . . .

The comparison is strict. A strategy starts from the identity guess, locks each correct entry and uses a fixed component for each number of wrong positions. An inductive strategy right-shifts items at every smaller size and uses a derangement at the full size. CSL uses the left shift at that full size. [Primary text](https://www.dmlett.com/archive/v17/DML26_v17_pp93-100.pdf#page=8)

| Source clause | Lean |
| --- | --- |
| All lengths \(n\ge4\) | `∀ (n : ℕ) (hn : 4 ≤ n)` |
| Any other fixed inductive strategy of the same length | `top : LegalTop n` is a derangement and `top ≠ csl n hn`. `component` uses `top` at size \(n\) and the rightward rotation at smaller sizes. |
| Each guess locks correct entries and permutes the wrong entries | `guess` starts from the identity. `next` ranks the wrong positions in increasing order, applies the inverse destination map to read the old entries and fixes the complement. |
| Offending secrets | `offending` requires two natural-number times \(s<t\) and a position with the same incorrect value at both times. `offenders` filters all permutations of `Fin n`. |
| Strict excess of the CSL count | `(offenders top).card < (offenders (csl n hn)).card` |
| Refutation | `result : ¬ claim` |

## Motivation

The count measures how many secrets cause a strategy to duplicate incorrect information. Section 4 reports four offending secrets for CSL at length four and conjectures a strict comparison with every competing inductive strategy. [Primary text](https://www.dmlett.com/archive/v17/DML26_v17_pp93-100.pdf#page=8)

## Gap

The published comparison is conjectural. A tie with one legal top component at one length suffices to refute it. [Preregistration #43356](https://github.com/the-omega-institute/trureturing/issues/43356)

## Route

At length four, compare the CSL top component \([4,1,2,3]\) with \((12)(34)=[2,1,4,3]\) in one-based destination notation. The lower components are the same for both strategies. The certificate enumerates the 24 permutations as secrets and verifies the following partitions.

| Top component | All offending secrets |
| --- | --- |
| CSL | \(2413, 3142, 3421, 4312\) |
| \((12)(34)\) | \(3412, 3421, 4312, 4321\) |

Every listed secret has repeated an incorrect position-value pair by guess three. Every other secret for the respective component is solved by guess four with no repetition of an incorrect pair through guess four. Once solved, every position stays locked. Any pair of times with a later time at or after a solved guess therefore cannot witness an incorrect repetition.

## Falsifier

The two offending sets each have cardinality four. The top component \((12)(34)\) is a derangement distinct from the length-four left shift, so the conjectured strict comparison would require \(4<4\).

## Evidence

The Lean proof derives both cardinalities from the exact partitions and proves stationarity after solving for every length. [Lean result](../D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation.lean) · [Source note](../Library/Combinatorics/hiveley2026repetition.md)

## Triage

- **Refuted.** The strict count comparison fails at length four.
- **Direct consequence.** For the four offending secrets of the competitor, guesses 1234 and 2143 are both wholly wrong. The involutive top component returns the third guess to the identity.
- **Unresolved here.** The weak comparison asks whether CSL attains a maximum offending count, allowing ties, at every length \(n\ge4\). The two equal counts are compatible with that statement.

## ASSUMED-UNVERIFIED

Worldwide priority beyond the preregistration is unverified.
